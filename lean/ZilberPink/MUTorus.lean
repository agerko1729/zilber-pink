import ZilberPink.MUCenter
import ZilberPink.MRConjugation

/-!
# Joint tori and uniqueness for full monodromy

After conjugating the loop image, the ratio of the two
torus operators is central in algebraic monodromy. It
depends continuously on the nonzero complex parameter.
Finiteness of the center forces it to be the identity.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V W : Variation M r} {hs : M.Smooth} {z : X} {A : Mat r}
    (h : V.LoopMap W z (sandwich A A⁻¹)) (hw : V.weight = W.weight) (hA : A.det ≠ 0)

include h hw hA in
private theorem LoopMap.ratio_mem_center (hs : M.Smooth) {B C : Mat r}
    (hb : B ∈ V.algebraicMonodromy z) (hc : C ∈ W.algebraicMonodromy z)
    (hu : block B C ∈ (V.directSum W hw).genericGroup z) :
    C⁻¹ * (A * B * A⁻¹) ∈ W.monodromyCenter z := by
  have hG := W.rational_algebraicMonodromy z
  have ha' := isUnit_iff_ne_zero.mpr hA
  have hb' := isUnit_iff_ne_zero.mpr hb.1
  have hc' := isUnit_iff_ne_zero.mpr hc.1
  refine ⟨hG.mul_mem _ (hG.inv_mem hc) _ (h.maps_conjugation hA hb), ?_⟩
  intro e he
  obtain ⟨T, ht, he⟩ := h.onto.ge (W.algebraicMonodromy_le_loopSpan z (mem_matrixClosure _ he))
  have hh := (h.equivariant hw hs hu ht).2
  change A * (B * T * B⁻¹) * A⁻¹ = C * (A * T * A⁻¹) * C⁻¹ at hh
  rw [← he]
  change C⁻¹ * (A * B * A⁻¹) * (A * T * A⁻¹) = (A * T * A⁻¹) * (C⁻¹ * (A * B * A⁻¹))
  calc
    _ = C⁻¹ * (A * (B * T * B⁻¹) * A⁻¹) * (A * B * A⁻¹) := by
      simp only [mul_assoc, A.nonsing_inv_mul_cancel_left _ ha', B.nonsing_inv_mul_cancel_left _ hb']
    _ = _ := by rw [hh]; simp only [mul_assoc, C.nonsing_inv_mul_cancel_left _ hc']

variable (hV : V.FullMonodromyLie hs z) (hW : W.FullMonodromyLie hs z) {B C : Mat r}
include h hw hA hV hW

theorem LoopMap.torus_unique (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hb : hodgeTorus V.weight V.label B ⊆ V.genericGroup z)
    (hc : hodgeTorus W.weight W.label C ⊆ W.genericGroup z)
    (hu : ∀ t ≠ 0, block (torusOperator V.weight V.label B t) (torusOperator W.weight W.label C t) ∈
      (V.directSum W hw).genericGroup z)
    {t : ℂ} (ht : t ≠ 0) :
    A * torusOperator V.weight V.label B t = torusOperator W.weight W.label C t * A := by
  let b := torusOperator V.weight V.label B
  let c := torusOperator W.weight W.label C
  let U := ({0}ᶜ : Set ℂ)
  let f := fun t => c t⁻¹ * (A * b t * A⁻¹)
  have hn : ∀ y ∈ U, y ≠ 0 := fun _ h => h
  have hbt : ContinuousOn b U := continuousOn_pi.mpr fun i =>
    continuousOn_pi.mpr (torusOperator_continuousOn _ _ _ hn i)
  have hct : ContinuousOn c U := continuousOn_pi.mpr fun i =>
    continuousOn_pi.mpr (torusOperator_continuousOn _ _ _ hn i)
  have hci := hct.comp (continuousOn_id.inv₀ hn) (show MapsTo (fun t : ℂ => t⁻¹) U U from fun _ h => inv_ne_zero h)
  have hf : ContinuousOn f U := hci.mul ((continuousOn_const.mul hbt).mul continuousOn_const)
  have hsub : f '' U ⊆ W.monodromyCenter z := by
    rintro _ ⟨y, hy, rfl⟩
    have hi := hV.torus_le hB hb (torusOperator_mem _ _ _ hB (hn _ hy))
    have hj := hW.torus_le hC hc (torusOperator_mem _ _ _ hC (hn _ hy))
    have hh := h.ratio_mem_center hw hA hs hi hj (hu _ (hn _ hy))
    rwa [torusOperator_inverse _ _ hC (hn _ hy)] at hh
  have hh : (f '' U).Subsingleton := by
    have hU : IsPreconnected U := (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
    by_contra he
    exact (hU.image f hf).infinite_of_nontrivial (not_subsingleton_iff.mp he) ((W.finite_monodromyCenter z hs).subset hsub)
  have ha' := isUnit_iff_ne_zero.mpr hA
  have hc' : IsUnit (c t).det := isUnit_iff_ne_zero.mpr (torus_invertible _ _ _ hC (torusOperator_mem _ _ _ hC ht))
  have he : (c t)⁻¹ * (A * b t * A⁻¹) = 1 := by
    have h₁ := hh (mem_image_of_mem _ (show t ∈ U from ht)) (mem_image_of_mem _ (show (1 : ℂ) ∈ U from one_ne_zero))
    simpa only [f, b, c, inv_one, torusOperator_one _ _ _ hB, torusOperator_one _ _ _ hC,
      torusOperator_inverse _ _ hC ht, one_mul, mul_one, A.mul_nonsing_inv ha'] using h₁
  change A * b t = c t * A
  simpa only [mul_assoc, (c t).mul_nonsing_inv_cancel_left _ hc', A.nonsing_inv_mul ha', mul_one, one_mul] using
    congrArg (fun T => c t * T * A) he

end ZilberPink.Coordinates.Variation
