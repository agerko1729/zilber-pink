import ZilberPink.GermAnalytic
import ZilberPink.PlotLift

/-!
# Nonmeagre images and submersions on regular plots

Pass to a countable cover by images of holomorphic maps. Some
compact piece carrying a holomorphic section has interior. We
lift a neighborhood of a value outside the given meagre set
and factor the lift through a local plot of the subvariety.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d k : ℕ} (M : ProjectiveModel X n)
    {Y : Subvariety X} {F : X → Vec k} {U : Set X}

private theorem exists_nonmeagre_plot (ho : IsOpen (M.value ⁻¹' U))
    (hf : ∀ y ∈ U, M.GermAnalytic F y)
    (hp : ∀ y ∈ (Y : Set X) ∩ U, Nonempty (M.LocalPlot (Y : Set X) y d))
    (hn : ¬ IsMeagre (F '' ((Y : Set X) ∩ U))) :
    ∃ (g : Vec d → X) (W : Set (Vec d)), IsOpen W ∧ MapsTo g W ((Y : Set X) ∩ U) ∧
      (∀ t ∈ W, M.Plot (fun s => g (t + s))) ∧ AnalyticOnNhd ℂ (F ∘ g) W ∧
      ¬ IsMeagre ((F ∘ g) '' W) := by
  let A := M.value ⁻¹' ((Y : Set X) ∩ U)
  have he (z : A) : ∃ (g : Vec d → X) (W : Set (Vec d)), IsOpen W ∧
      MapsTo g W ((Y : Set X) ∩ U) ∧ (∀ t ∈ W, M.Plot (fun s => g (t + s))) ∧
      AnalyticOnNhd ℂ (F ∘ g) W ∧
      ∀ᶠ w in 𝓝 z.val, M.value w ∈ (Y : Set X) → M.value w ∈ g '' W := by
    let x := M.value z.val
    obtain ⟨P⟩ := hp x z.property
    have hu := (M.isOpen_points_iff _).mp ho x z.property.2
    have ha := ((P.center.symm ▸ hf x z.property.2).plot P.plot).eventually_analyticAt
    obtain ⟨W, hW, hw, hw₀⟩ := mem_nhds_iff.mp
      ((P.lands.and (P.plot.eventually_of_near (P.center.symm ▸ hu))).and (P.plot.eventually_plot.and ha))
    refine ⟨P.g, W, hw, fun _ ht => (hW ht).1, fun _ ht => (hW ht).2.1,
      fun _ ht => (hW ht).2.2, (M.eventually_point_iff x _).mpr ?_⟩
    apply P.near_on_of_eventually z.property.1
    filter_upwards [hw.mem_nhds hw₀] with t ht
    exact ⟨t, ht, rfl⟩
  choose g W hw hg hplot ha hnear using he
  let B (z : A) := {w | M.value w ∈ (Y : Set X) → M.value w ∈ g z '' W z}
  obtain ⟨T, hT, ht⟩ := (HereditarilyLindelofSpace.isLindelof A).elim_nhds_subcover'
    (fun z hz => B ⟨z, hz⟩) (fun z hz => hnear ⟨z, hz⟩)
  have hsub : F '' ((Y : Set X) ∩ U) ⊆ ⋃ z ∈ T, (F ∘ g z) '' W z := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (ht (show M.point x ∈ A from hx))
    obtain ⟨t, htw, he⟩ := hzx hx.1
    exact mem_iUnion₂.mpr ⟨z, hz, t, htw, congrArg F he⟩
  obtain ⟨z, _, hz⟩ := exists_of_not_isMeagre_biUnion hT (fun h => hn (h.mono hsub))
  exact ⟨g z, W z, hw z, hg z, hplot z, ha z, hz⟩

private theorem surjective_of_lift {p : Vec k → X} (hp : M.Plot p)
    (hY : ∀ᶠ t in 𝓝 0, p t ∈ (Y : Set X)) (A : M.LocalPlot (Y : Set X) (p 0) d)
    (hf : M.GermAnalytic F (p 0)) {z : Vec k} (he : F ∘ p =ᶠ[𝓝 0] fun t => z + t) :
    Function.Surjective (fderiv ℂ (F ∘ A.g) 0) := by
  obtain ⟨_, ha, hc⟩ := A.factor hp hY
  let q := A.q ∘ M.chart A.j ∘ p
  have hq : AnalyticAt ℂ q 0 := A.analytic.comp_of_eq ha rfl
  have h₀ : q 0 = 0 := A.origin
  have hg : AnalyticAt ℂ (F ∘ A.g) (q 0) := by
    rw [h₀]
    exact (A.center.symm ▸ hf).plot A.plot
  have he' : (F ∘ A.g) ∘ q =ᶠ[𝓝 0] fun t => z + t := by
    filter_upwards [hc, he] with t ht ht'
    exact (congrArg F ht.symm).trans ht'
  have hd := he'.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp 0 hg.differentiableAt hq.differentiableAt, h₀,
    fderiv_const_add, fderiv_fun_id] at hd
  exact fun v => ⟨fderiv ℂ q 0 v, DFunLike.congr_fun hd v⟩

/-- A nonmeagre image of the regular part contains a value outside
any prescribed meagre set with a submersive local parametrization. -/
theorem exists_submersion_of_nonmeagre [IrreducibleSpace X] (ho : IsOpen (M.value ⁻¹' U))
    (hf : ∀ y ∈ U, M.GermAnalytic F y)
    (hreg : ∀ y ∈ (Y : Set X) ∩ U, Nonempty (M.ImmersedPlot Y y (Order.height Y).toNat))
    {R : Set (Vec k)} (hr : IsMeagre R) (hn : ¬ IsMeagre (F '' ((Y : Set X) ∩ U))) :
    ∃ y ∈ (Y : Set X) ∩ U, F y ∉ R ∧ ∃ B : M.ImmersedPlot Y y (Order.height Y).toNat,
      Function.Surjective (fderiv ℂ (F ∘ B.g) 0) := by
  obtain ⟨g, W, hw, hg, hplot, ha, hn'⟩ := M.exists_nonmeagre_plot ho hf
    (fun y hy => (hreg y hy).map fun B => B.toLocalPlot) hn
  obtain ⟨C, hc, hC, hsub⟩ := analytic_sectionCover hw ha
  obtain ⟨c, hcm, hnm⟩ := exists_of_not_isMeagre_biUnion hc (fun h => hn' (h.mono hsub))
  obtain ⟨hK, hs, hm, he⟩ := hC c hcm
  have hne : (interior c.2).Nonempty := by
    by_contra h
    apply hnm
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense, hK.isClosed.closure_eq]
    exact not_nonempty_iff_eq_empty.mp h
  have hav : ¬ interior c.2 ⊆ R := fun h => not_isMeagre_of_isOpen isOpen_interior hne (hr.mono h)
  obtain ⟨z, hz, hzR⟩ := not_subset.mp hav
  let b := fun t => z + t
  have hb : AnalyticAt ℂ b 0 := analyticAt_const.add analyticAt_id
  have hb₀ : b 0 = z := add_zero z
  have ht : ∀ᶠ t in 𝓝 0, b t ∈ c.2 := hb.continuousAt.eventually
    (hb₀.symm ▸ mem_interior_iff_mem_nhds.mp hz)
  let q := c.1 ∘ b
  have hq : AnalyticAt ℂ q 0 := (hs z (interior_subset hz)).comp_of_eq hb hb₀
  let p := g ∘ q
  have hp : M.Plot p := Plot.comp_at (hplot _ (hm ht.self_of_nhds)) hq
  have hpu : ∀ᶠ t in 𝓝 0, p t ∈ (Y : Set X) ∩ U := ht.mono fun _ h => hg (hm h)
  have he' : F ∘ p =ᶠ[𝓝 0] b := ht.mono fun _ h => he _ h
  have h₀ : F (p 0) = z := he'.eq_of_nhds.trans hb₀
  obtain ⟨B⟩ := hreg _ hpu.self_of_nhds
  refine ⟨p 0, hpu.self_of_nhds, h₀.symm ▸ hzR, B, ?_⟩
  exact M.surjective_of_lift hp (hpu.mono fun _ h => h.1) B.toLocalPlot
    (hf _ hpu.self_of_nhds.2) he'

end ZilberPink.Coordinates.ProjectiveModel
