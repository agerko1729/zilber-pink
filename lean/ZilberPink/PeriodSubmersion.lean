import ZilberPink.FlagCoordinates
import ZilberPink.GenericSubmersion
import Mathlib.Topology.Baire.Lemmas

namespace ZilberPink.Coordinates

open Filter Module Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k d r : ℕ}
    {M : ProjectiveModel X n} {Y : Subvariety X} {E : Set X}

namespace ProjectiveModel

/-- The rank attained by a plot is attained or exceeded on a
full-dimensional regular chart arbitrarily close to its center. -/
theorem exists_regular_rank_of_plot (hs : M.Smooth) (hc : AnalyticCover M (Y : Set X))
    (he : IsClosed E) (hn : ¬ (Y : Set X) ⊆ E) {g : Vec d → X} (hg : M.Plot g)
    (hy : ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set X)) {F : X → Vec k} (hf : M.GermAnalytic F (g 0))
    {P : X → Prop} (hp : M.Near (g 0) P) :
    ∃ y ∈ (Y : Set X), y ∉ E ∧ P y ∧ ∃ B : M.ImmersedPlot Y y (Order.height Y).toNat,
      finrank ℂ (fderiv ℂ (F ∘ g) 0).toLinearMap.range ≤
        finrank ℂ (fderiv ℂ (F ∘ B.g) 0).toLinearMap.range := by
  let D := fderiv ℂ (F ∘ g) 0
  let R := D.toLinearMap.range
  let e := (finBasis ℂ R).equivFun
  let L := LinearMap.toContinuousLinearMap (e.toLinearMap.comp R.subtype.leftInverse)
  have hL : (L.comp D).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro w
    obtain ⟨v, hv⟩ := (e.symm w).property
    refine ⟨v, ?_⟩
    change e (R.subtype.leftInverse (D.toLinearMap v)) = w
    rw [hv]
    exact (congrArg e (LinearMap.leftInverse_apply_of_inj R.ker_subtype (e.symm w))).trans
      (e.apply_symm_apply w)
  let U := {y | M.Near y (fun z => M.GermAnalytic F z ∧ P z)}
  have hu : IsOpen (M.value ⁻¹' U) := (M.isOpen_points_iff _).mpr fun _ h => Near.near h
  have h₀ : g 0 ∈ U := hf.near.and hp
  let G := L ∘ F
  have ha : ∀ y ∈ U, M.GermAnalytic G y := fun y h => (Near.self h).1.comp (L.analyticAt _)
  have hd : HasStrictFDerivAt (G ∘ g) (L.comp D) 0 :=
    L.hasStrictFDerivAt.comp 0 (hf.plot hg).hasStrictFDerivAt
  have hnh : G '' ((Y : Set X) ∩ U) ∈ 𝓝 ((G ∘ g) 0) := by
    rw [← hd.map_nhds_eq_of_surj hL, Filter.mem_map]
    filter_upwards [hy, hg.continuousAt_point.eventually (hu.mem_nhds h₀)] with t ht h
    exact ⟨g t, ⟨ht, h⟩, rfl⟩
  obtain ⟨W, hsub, ho, hw⟩ := mem_nhds_iff.mp hnh
  have hnm : ¬ IsMeagre (G '' ((Y : Set X) ∩ U)) :=
    fun h => not_isMeagre_of_isOpen ho ⟨_, hw⟩ (h.mono hsub)
  obtain ⟨y, ⟨hy, hU⟩, hE, B, hB⟩ := exists_generic_submersion hs hc hu ha hnm he hn
  obtain ⟨hF, hP⟩ := Near.self hU
  let D' := fderiv ℂ (F ∘ B.g) 0
  have hD' : fderiv ℂ (G ∘ B.g) 0 = L.comp D' :=
    (L.hasFDerivAt.comp 0 ((B.center.symm ▸ hF).plot B.plot).differentiableAt.hasFDerivAt).fderiv
  rw [hD'] at hB
  have hsurj : Function.Surjective (L.toLinearMap.comp D'.toLinearMap.range.subtype) := by
    intro v
    obtain ⟨w, hw⟩ := hB v
    exact ⟨⟨D' w, w, rfl⟩, hw⟩
  refine ⟨y, hy, hE, hP, B, ?_⟩
  simpa only [finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_surjective hsurj

end ProjectiveModel

namespace Variation

variable (V : Variation M r)

/-- Maximal period rank is realized on a regular chart outside
any prescribed proper algebraic condition. -/
theorem exists_period_submersion (hs : M.Smooth) (hc : AnalyticCover M (Y : Set X))
    (he : IsClosed E) (hn : ¬ (Y : Set X) ⊆ E) :
    ∃ (x : X) (B : M.ImmersedPlot Y x (Order.height Y).toNat) (i : X)
      (F : Vec (Order.height Y).toNat → Mat r), x ∈ (Y : Set X) ∧ x ∉ E ∧ x ∈ V.patch i ∧
      HorizontalFrame V.label (V.H i ∘ B.g) F ∧ (flagRank V.label F : ℤ) = V.data.p Y := by
  classical
  obtain ⟨i, g, C, hg, hy, hC, hk⟩ :=
    Nat.findGreatest_spec (Nat.zero_le (r * r)) (V.periodTest_zero Y.isIrreducible.1)
  have hmax : (flagRank V.label C : ℤ) = V.data.p Y :=
    congrArg (fun n : ℕ => (n : ℤ)) (flagRank_eq_dim hC.flags.self_of_nhds.1 hk)
  have hi := hy.self_of_nhds.1
  obtain ⟨k, H, hH, hprop⟩ := V.exists_flag_coordinates hs hi
  obtain ⟨x, hx, hE, ⟨hxi, hxrank⟩, B, hB⟩ :=
    ProjectiveModel.exists_regular_rank_of_plot hs hc he hn hg (hy.mono fun _ h => h.2)
      hH ((V.openPatch i _ hi).and hprop)
  have hbi : B.g 0 ∈ V.patch i := B.center.symm ▸ hxi
  obtain ⟨F, hF⟩ := V.transversality i _ B.g B.plot (B.plot.eventually_of_near (V.openPatch i _ hbi))
  rw [hprop.self.2 _ _ _ rfl hg hC, hxrank.2 _ _ _ B.center B.plot hF] at hB
  exact ⟨x, B, i, F, hx, hE, hxi, hF, le_antisymm (V.flagRank_le_period B.plot B.lands hbi hF)
    (hmax.symm.le.trans (Int.ofNat_le.mpr hB))⟩

end Variation
end ZilberPink.Coordinates
