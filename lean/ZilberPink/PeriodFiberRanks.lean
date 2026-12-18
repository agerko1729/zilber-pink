import ZilberPink.SmoothPeriod

/-!
# Comparing holomorphic maps by their local fibers

On a smooth source, work on the dense regular part of an
irreducible subvariety. One inclusion of central fibers suffices
to compare a differential rank with ranks arbitrarily nearby.
Ramification at the central point is allowed.
-/

namespace ZilberPink.Coordinates

open Set Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k l r : ℕ}
  {M : ProjectiveModel X n} {Y : Subvariety X} {x : X} {F : X → Vec k} {H : X → Vec l}

/-- If the fiber of H is contained locally in the fiber of F,
the rank of F is attained or exceeded by H arbitrarily near. -/
theorem ProjectiveModel.ImmersedPlot.exists_rank_of_fiber_subset
    (A : M.ImmersedPlot Y x (Order.height Y).toNat) (hs : M.Smooth)
    (hf : M.GermAnalytic F x) (hh : M.GermAnalytic H x)
    (hi : M.Near x (fun y => y ∈ (Y : Set X) → H y = H x → F y = F x))
    {P : X → Prop} (hn : M.Near x P) :
    ∃ (y : X) (B : M.ImmersedPlot Y y (Order.height Y).toNat), P y ∧
      finrank ℂ (fderiv ℂ (F ∘ A.g) 0).toLinearMap.range ≤
        finrank ℂ (fderiv ℂ (H ∘ B.g) 0).toLinearMap.range := by
  obtain ⟨s, Q, he, hQ, hiff⟩ := A.toLocalPlot.exists_isolating_coordinates hf
  have hx : x ∈ (Y : Set X) := A.center ▸ A.lands.self_of_nhds
  obtain ⟨T, hT⟩ := M.exists_full_sheet hx
  have h : M.Near x (fun y => M.point y ∈ closure T.S → H y = H x → Q y = Q x → y = x) := by
    rw [hT]
    exact (hi.and hiff).mono fun _ hy hm hv => hy.2 hm (hy.1 hm hv)
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  obtain ⟨y, B, hy, hB⟩ := T.exists_full_rank L hh hQ h hn
  refine ⟨y, B, hy, ?_⟩
  change s + finrank ℂ (fderiv ℂ (F ∘ A.g) 0).toLinearMap.range = (Order.height Y).toNat at he
  omega

namespace Variation

variable (V : Variation M r) (hs : M.Smooth) {U : Set X}
  (ho : IsOpen (M.value ⁻¹' U)) (hf : ∀ x ∈ U, M.GermAnalytic F x)

include hs ho hf

/-- Holomorphic coordinates separating the marked fibers locally
on a nonempty classical open subset bound the period rank. -/
theorem period_le_of_local_fibers (hne : ((Y : Set X) ∩ U).Nonempty)
    (hi : ∀ x ∈ (Y : Set X) ∩ U, M.Near x (fun y => y ∈ (Y : Set X) → F y = F x → y ∈ V.flagFiber x x)) :
    V.data.p Y ≤ k := by
  obtain ⟨x, hx, hxU⟩ := hne
  obtain ⟨D, hD, hn, hreg⟩ := M.generic_immersedPlot Y
  have hcl : M.point x ∈ closure (M.value ⁻¹' ((Y : Set X) \ D)) := (M.closure_diff hD hn).symm ▸ hx
  obtain ⟨z, ⟨hz, hzD⟩, hzU⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
    (ho.mem_nhds (show M.point x ∈ M.value ⁻¹' U from hxU))).exists
  apply (V.periodBoundGerm_iff_smooth hs hz k).mp
  have hnear := (M.isOpen_points_iff _).mp (ho.sdiff (hD.preimage M.continuous_value)) (M.value z) ⟨hzU, hzD⟩
  refine hnear.mono fun y hy hyY => ?_
  obtain ⟨A⟩ := hreg y hyY hy.2
  obtain ⟨L⟩ := hs.2.exists_local_plot y
  obtain ⟨H, hH, he⟩ := V.exists_flag_coordinates_iff L (V.covers y)
  have hm : M.Near y (fun t => t ∈ (Y : Set X) → F t = F y → H t = H y) :=
    ((hi y ⟨hyY, hy.1⟩).and he).mono fun _ h ht hF => h.2.1.mpr (h.1 ht hF)
  obtain ⟨u, B, _, hB⟩ := A.exists_rank_of_fiber_subset hs hH (hf y hy.1) hm he
  have hr := hB.trans (fderiv ℂ (F ∘ B.g) 0).toLinearMap.range.finrank_le
  obtain ⟨C, hc⟩ := V.transversality y _ A.g A.plot
    (A.plot.eventually_of_near (V.openPatch _ _ (A.center.symm ▸ V.covers y)))
  apply (V.periodBoundAt_iff_local_rank A.toLocalPlot (V.covers y) hc).mpr
  rw [he.self.2 _ _ _ A.center A.plot hc] at hr
  simpa only [Vec, finrank_pi, Fintype.card_fin] using (Int.ofNat_le.mpr hr)

/-- A holomorphic map constant on local marked period fibers
cannot have nonmeagre image in dimension above the period rank. -/
theorem le_period_of_nonmeagre_image (hm : ¬ IsMeagre (F '' ((Y : Set X) ∩ U)))
    (hi : ∀ x ∈ (Y : Set X) ∩ U, M.Near x (fun y => y ∈ (Y : Set X) → y ∈ V.flagFiber x x → F y = F x)) :
    (k : ℤ) ≤ V.data.p Y := by
  have hn : ¬ (Y : Set X) ⊆ ∅ := by
    obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
    exact fun h => h hx
  obtain ⟨x, hx, _, A, ha⟩ := ProjectiveModel.exists_generic_submersion hs ho hf hm isClosed_empty hn
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  obtain ⟨H, hH, he⟩ := V.exists_flag_coordinates_iff L (V.covers x)
  have ht : M.Near x (fun y => y ∈ (Y : Set X) → H y = H x → F y = F x) :=
    ((hi x hx).and he).mono fun _ h hy h' => h.1 hy (h.2.1.mp h')
  obtain ⟨y, B, ⟨hy, he'⟩, hB⟩ := A.exists_rank_of_fiber_subset hs (hf x hx.2) hH ht
    ((V.openPatch x x (V.covers x)).and he)
  have hb := B.center.symm ▸ hy
  obtain ⟨C, hc⟩ := V.transversality x _ B.g B.plot (B.plot.eventually_of_near (V.openPatch _ _ hb))
  have heq : (fderiv ℂ (F ∘ A.g) 0).toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr ha
  rw [heq, finrank_top, finrank_pi, Fintype.card_fin, he'.2 _ _ _ B.center B.plot hc] at hB
  exact (Int.ofNat_le.mpr hB).trans (V.flagRank_le_period B.plot B.lands hb hc)

end Variation
end ZilberPink.Coordinates
