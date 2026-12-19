import ZilberPink.PeriodFiberRanks
import ZilberPink.SmoothImmersion

/-!
# Differential ranks in separating period coordinates

Holomorphic coordinates with the same local fibers as the
marked flags have the intrinsic period rank densely on a
smooth base chart. The differential of the quotient map
may lose rank at the center.
-/

namespace ZilberPink.Coordinates

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d k r l : ℕ} {M : ProjectiveModel X n}
    {x : X} {F : X → Vec k}

private theorem rank_le_local (A : M.LocalPlot univ x d) (hf : M.GermAnalytic F x)
    {g : Vec l → X} (hg : M.Plot g) (he : g 0 = x) :
    finrank ℂ (fderiv ℂ (F ∘ g) 0).toLinearMap.range ≤ finrank ℂ (fderiv ℂ (F ∘ A.g) 0).toLinearMap.range := by
  subst x
  obtain ⟨_, ha, he⟩ := A.factor hg (.of_forall fun _ => mem_univ _)
  let q := A.q ∘ M.chart A.j ∘ g
  have hq : AnalyticAt ℂ q 0 := A.analytic.comp_of_eq ha rfl
  have h₀ : q 0 = 0 := A.origin
  have hf' : AnalyticAt ℂ (F ∘ A.g) 0 := (A.center.symm ▸ hf).plot A.plot
  have he' : F ∘ g =ᶠ[𝓝 0] (F ∘ A.g) ∘ q := he.mono fun _ h => congrArg F h
  rw [he'.fderiv_eq, fderiv_comp 0 (h₀.symm ▸ hf'.differentiableAt) hq.differentiableAt, h₀]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

namespace Variation

variable [IrreducibleSpace X] (V : Variation M r) (hs : M.Smooth)

include hs in
private theorem rank_le_of_flag_fibers {g : Vec d → X} (hg : M.Plot g) (h₀ : g 0 = x)
    (hf : M.GermAnalytic F x) (hi : M.Near x (fun y => y ∈ V.flagFiber x x → F y = F x)) :
    (finrank ℂ (fderiv ℂ (F ∘ g) 0).toLinearMap.range : ℤ) ≤ V.data.p (whole X) := by
  obtain ⟨A⟩ := hs.2.immersedPlot x
  have hr := rank_le_local A.toLocalPlot hf hg h₀
  obtain ⟨H, hH, he⟩ := V.exists_flag_coordinates_iff A.toLocalPlot (V.covers x)
  have ht : M.Near x (fun y => y ∈ (whole X : Set X) → H y = H x → F y = F x) :=
    (hi.and he).mono fun _ h _ hh => h.1 (h.2.1.mp hh)
  obtain ⟨y, B, ⟨hy, he'⟩, hB⟩ := A.exists_rank_of_fiber_subset hs hf hH ht
    ((V.openPatch x x (V.covers x)).and he)
  have hb := B.center.symm ▸ hy
  obtain ⟨C, hc⟩ := V.transversality x _ B.g B.plot (B.plot.eventually_of_near (V.openPatch _ _ hb))
  rw [he'.2 _ _ _ B.center B.plot hc] at hB
  exact (Int.ofNat_le.mpr (hr.trans hB)).trans (V.flagRank_le_period B.plot B.lands hb hc)

include hs in
theorem rank_separating_period_coordinates (A : M.LocalPlot univ x d)
    (hn : M.Near x (fun y => M.GermAnalytic F y ∧ M.Near y (fun t => F t = F y ↔ t ∈ V.flagFiber y y))) :
    (∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (F ∘ A.g) t).toLinearMap.range ≤ (V.data.p (whole X)).toNat) ∧
    (∃ᶠ t in 𝓝 0, (V.data.p (whole X)).toNat ≤ finrank ℂ (fderiv ℂ (F ∘ A.g) t).toLinearMap.range) := by
  have he (t : Vec d) : fderiv ℂ (F ∘ fun s => A.g (t + s)) 0 = fderiv ℂ (F ∘ A.g) t := by
    change fderiv ℂ (fun s => (F ∘ A.g) (t + s)) 0 = _
    rw [fderiv_comp_add_left, add_zero]
  constructor
  · filter_upwards [A.plot.eventually_plot, A.plot.eventually_of_near (A.center.symm ▸ hn)] with t hp h
    have hr := V.rank_le_of_flag_fibers hs hp (congrArg A.g (add_zero t)) h.1
      (h.2.mono fun _ hy => hy.mpr)
    rw [he] at hr
    omega
  · by_contra! hlow
    have hb : M.Near x (fun y => ∀ B : M.ImmersedPlot (whole X) y (Order.height (whole X)).toNat,
        finrank ℂ (fderiv ℂ (F ∘ B.g) 0).toLinearMap.range < (V.data.p (whole X)).toNat) := by
      refine (hn.and (A.near_recenter hlow)).mono fun y hy B => ?_
      obtain ⟨hr, _, L, hL⟩ := hy.2 (mem_univ y)
      have hr' := rank_le_local L hy.1.1 B.plot B.center
      rw [hL, he] at hr'
      exact hr'.trans_lt hr
    have hp : V.data.p (whole X) ≤ V.data.p (whole X) - 1 := by
      apply (V.periodBoundGerm_iff_smooth hs (Y := whole X) (mem_univ x) _).mp
      refine (hn.and hb.near).mono fun y hy _ => ?_
      obtain ⟨B⟩ := hs.2.immersedPlot y
      obtain ⟨H, hH, he⟩ := V.exists_flag_coordinates_iff B.toLocalPlot (V.covers y)
      have hm : M.Near y (fun t => t ∈ (whole X : Set X) → F t = F y → H t = H y) :=
        (hy.1.2.and he).mono fun _ h _ hF => h.2.1.mpr (h.1.mp hF)
      obtain ⟨u, C, hu, hC⟩ := B.exists_rank_of_fiber_subset hs hH hy.1.1 hm hy.2
      have hr := hC.trans_lt (hu C)
      obtain ⟨D, hd⟩ := V.transversality y _ B.g B.plot
        (B.plot.eventually_of_near (V.openPatch _ _ (B.center.symm ▸ V.covers y)))
      apply (V.periodBoundAt_iff_local_rank B.toLocalPlot (V.covers y) hd).mpr
      rw [he.self.2 _ _ _ B.center B.plot hd] at hr
      omega
    omega

end Variation
end ZilberPink.Coordinates
