import ZilberPink.PureVariations.FlatCoordinates
import ZilberPink.CornerStepMatch
import ZilberPink.EllipticModularColumns

/-!
# Constancy of the Hodge numbers

The holomorphic frame and section tests in arbitrary markings are in
`ZilberPink.PureVariations.FlatCoordinates`.

Holomorphic sections extending a basis stay independent near the center.
Applying this to two opposite steps whose dimensions sum to the rank
gives local constancy. On an irreducible base we can then use one list
of Hodge indices in every marking.
-/

namespace ZilberPink.Coordinates.PureVariations

open Set Filter Module LatticeSheaf
open scoped Topology
noncomputable section

variable {d r : ℕ}

private theorem eventually_rank_le {U : Vec d → ℤ → Set (Vec r)}
    (h : HorizontalSteps U) (p : ℤ) (S : Submodule ℂ (Vec r)) (he : (S : Set _) = U 0 p) :
    ∀ᶠ t in 𝓝 0, ∀ T : Submodule ℂ (Vec r), (T : Set _) = U t p →
      finrank ℂ S ≤ finrank ℂ T := by
  let b := finBasis ℂ S
  choose g ha hg hm using fun i => h.generated p (b i).val (he ▸ (b i).property)
  have hi : LinearIndependent ℂ (fun i => g i 0) := by
    simp only [hg]
    exact b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hc : ContinuousAt (fun t i => g i t) 0 :=
    continuousAt_pi.mpr fun i => (ha i).continuousAt
  filter_upwards [hc.tendsto.eventually (isOpen_setOf_linearIndependent.mem_nhds hi),
    eventually_all.mpr hm] with t ht hm'
  intro T hT
  rw [← hT] at hm'
  have hl : LinearIndependent ℂ (fun i => (⟨g i t, hm' i⟩ : T)) :=
    LinearIndependent.of_comp T.subtype ht
  simpa only [Fintype.card_fin] using hl.fintype_card_le_finrank

private theorem perm_of_step_ranks {a b : Fin r → ℤ} {B C : Mat r}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : ∀ p, finrank ℂ (stepSpace a B p) = finrank ℂ (stepSpace b C p)) :
    ∃ s : Equiv.Perm (Fin r), b ∘ s = a := by
  let upper (c : Fin r → ℤ) (p : ℤ) := Finset.univ.filter (fun j => p ≤ c j)
  have hu (p) : (upper a p).card = (upper b p).card := by
    simpa only [JointCusp.Corner.step_rank a p hB, JointCusp.Corner.step_rank b p hC] using h p
  have hc (c : Fin r → ℤ) (p : ℤ) :
      Fintype.card {j // c j = p} = (upper c p).card - (upper c (p+1)).card := by
    have hi : upper c (p+1) ⊆ upper c p := by
      intro j hj
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    have he : Finset.univ.filter (fun j => c j = p) = upper c p \ upper c (p+1) := by
      ext j
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      omega
    rw [Fintype.card_subtype, he, Finset.card_sdiff_of_subset hi]
  let e (p : ℤ) : {j // a j = p} ≃ {j // b j = p} :=
    Fintype.equivOfCardEq (by rw [hc, hc, hu, hu])
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

private theorem rank_in_chart {A : M.analyticBase.Sheaf AddCommGrpCat.{0}}
    (e : Frames A.presheaf r) (F : StalkSteps A.presheaf) {i x : X}
    (hi : M.point x ∈ e.U (M.point i)) {a : Fin r → ℤ} {B : Mat r}
    (he : ∀ p, step a B p = e.chartStep F (M.point i) (M.point x) p) (p : ℤ) :
    finrank ℂ (stepSpace a B p) = finrank ℂ (F (M.point x) p) := by
  let f := (e.marking (M.point i)).complexCoordinates hi
  have h : stepSpace a B p = (F (M.point x) p).map f.toLinearMap := by
    apply SetLike.coe_injective
    exact (he p).trans (e.chartStep_eq F hi p)
  rw [h, f.finrank_map_eq]

/-- Local generation and pointwise polarized splittings give a common
list of first Hodge indices. No continuity of the chosen splittings is needed. -/
theorem exists_common_label [IrreducibleSpace X] (_hs : M.Smooth)
    (A : M.analyticBase.Sheaf AddCommGrpCat.{0}) (e : Frames A.presheaf r)
    (F : StalkSteps A.presheaf) (w : ℤ) (Q : X → Matrix (Fin r) (Fin r) ℚ)
    (hp : ∀ (i x : X), M.point x ∈ e.U (M.point i) → ∃ (a : Fin r → ℤ) (B : Mat r),
      Polarized w a (Q i) B ∧ ∀ p, step a B p = e.chartStep F (M.point i) (M.point x) p)
    (hh : ∀ x, ∃ (d : ℕ) (P : M.LocalPlot univ x d),
      HorizontalSteps (fun t => e.chartStep F (M.point x) (M.point (P.g t)))) :
    ∃ a : Fin r → ℤ, ∀ (i x : X), M.point x ∈ e.U (M.point i) → ∃ B : Mat r,
      Polarized w a (Q i) B ∧ ∀ p, step a B p = e.chartStep F (M.point i) (M.point x) p := by
  let D (p : ℤ) (z : M.Points) := finrank ℂ (F z p)
  have hd (x : X) (p : ℤ) : D p (M.point x) + D (w+1-p) (M.point x) = finrank ℂ (Vec r) := by
    obtain ⟨a, B, hB, he⟩ := hp x x (e.covers _)
    simpa only [rank_in_chart e F (e.covers _) he] using WeightEstimate.finrank_steps hB.basis hB p
  have hl (x : X) (p : ℤ) : ∀ᶠ z in 𝓝 (M.point x), D p (M.point x) ≤ D p z := by
    obtain ⟨a, B, hB, he⟩ := hp x x (e.covers _)
    obtain ⟨d, P, hP⟩ := hh x
    apply (M.eventually_point_iff x _).mpr
    apply P.near_of_eventually
    have hu : ∀ᶠ t in 𝓝 0, M.point (P.g t) ∈ e.U (M.point x) :=
      P.plot.continuousAt_point.tendsto.eventually
        ((e.U (M.point x)).isOpen.mem_nhds (by simpa [P.center] using e.covers (M.point x)))
    have ht := eventually_rank_le hP p (stepSpace a B p) (by rw [P.center]; exact he p)
    filter_upwards [hu, ht] with t hui hti
    obtain ⟨b, C, hC, hf⟩ := hp x (P.g t) hui
    have h := hti (stepSpace b C p) (hf p)
    rwa [rank_in_chart e F (e.covers _) he, rank_in_chart e F hui hf] at h
  have hc (p : ℤ) : IsLocallyConstant (D p) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
    filter_upwards [hl (M.value z) p, hl (M.value z) (w+1-p)] with y hy hy'
    have h₁ := hd (M.value z) p
    have h₂ := hd (M.value y) p
    simp only [M.point_value] at hy hy' h₁ h₂
    omega
  letI := M.pathConnected_points
  let y := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨a, B, hB, he⟩ := hp y y (e.covers _)
  refine ⟨a, fun i x hi => ?_⟩
  obtain ⟨b, C, hC, hf⟩ := hp i x hi
  have h (p) : finrank ℂ (stepSpace a B p) = finrank ℂ (stepSpace b C p) := by
    rw [rank_in_chart e F (e.covers _) he, rank_in_chart e F hi hf]
    exact (hc p).apply_eq_of_preconnectedSpace (M.point y) (M.point x)
  obtain ⟨s, hs⟩ := perm_of_step_ranks hB.basis hC.basis h
  exact ⟨ColumnOrder.reorder s C, ColumnOrder.polarized s C hs hC,
    fun p => (ColumnOrder.steps s C hs p).trans (hf p)⟩

end
end ZilberPink.Coordinates.PureVariations
