import ZilberPink.MOMatrixGroup
import ZilberPink.ENAction
import ZilberPink.Adjoint
import ZilberPink.LieNormalizer

/-!
# Normalizing a rational algebraic subgroup

It suffices to test forward conjugation on a dense set.
Regularity in the conjugator makes the normalizer rational.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords

variable {r : ℕ} {G : Set (Mat r)}

def groupNormalizer (G : Set (Mat r)) : Set (Mat r) :=
  {T | T.det ≠ 0 ∧ ∀ A ∈ G, T * A * T⁻¹ ∈ G}

theorem det_conjugate {A T : Mat r} (ht : T.det ≠ 0) : (T * A * T⁻¹).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht), Matrix.det_one, one_mul]

theorem mem_groupNormalizer_matrixClosure (Γ : Subgroup (RationalChange r)) {T : Mat r}
    (ht : T.det ≠ 0) (h : ∀ e ∈ Γ, T * e.l * T⁻¹ ∈ matrixClosure Γ) :
    T ∈ groupNormalizer (matrixClosure Γ) := by
  refine ⟨ht, fun A hA => ?_⟩
  refine (rational_matrixClosure Γ).mapsTo_frameClosure
    (F := fun X => T * X * T⁻¹) (S := RationalChange.l '' (Γ : Set (RationalChange r))) ?_ ?_ ?_ ?_ hA
  · intro i j
    exact FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.const (T i l)).mul (FrameRegular.entry l k)).mul (FrameRegular.const (T⁻¹ k j))
  · rintro _ ⟨e, _, rfl⟩
    exact e.det_left_ne_zero
  · exact fun _ ha => (det_conjugate ht).trans_ne ha.1
  · rintro _ ⟨e, he, rfl⟩
    exact h e he

theorem RationalGroup.rational_groupNormalizer (hG : RationalGroup G) : RationalGroup (groupNormalizer G) := by
  let S := groupNormalizer G
  have he : S = frameClosure S := by
    refine Subset.antisymm (fun _ h => ⟨h.1, subset_affine S h⟩) ?_
    intro T ht
    refine ⟨ht.1, fun A hA => ?_⟩
    refine hG.mapsTo_frameClosure (F := fun U => U * A * U⁻¹) ?_ (fun _ h => h.1) ?_
      (fun _ h => h.2 A hA) ht
    · intro i j
      exact FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
        (FrameRegular.entry i l).mul (FrameRegular.const (A l k))).mul (FrameRegular.inv_entry k j)
    · exact fun _ h => (det_conjugate h.1).trans_ne (hG.det_ne hA)
  change RationalGroup S
  rw [he]
  apply RegularHom.rational_closure
  · exact ⟨by simp, fun _ h => by simpa using h⟩
  · intro A hA B hB
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hA.1 hB.1, fun X hX => ?_⟩
    simpa only [Matrix.mul_inv_rev, mul_assoc] using hA.2 _ (hB.2 X hX)
  · intro σ T hT
    refine ⟨det_map_aut σ hT.1, fun A hA => ?_⟩
    have hm := hG.map_mem σ (hT.2 _ (hG.map_mem σ.symm hA))
    have h₁ : (A.map σ.symm).map σ = A := by ext; simp
    have h₂ : (T⁻¹).map σ = (T.map σ)⁻¹ := EndHodge.map_inv σ.toRingHom hT.1
    rwa [Matrix.map_mul, Matrix.map_mul, h₁, h₂] at hm

theorem RationalGroup.groupNormalizer_le (hG : RationalGroup G) :
    groupNormalizer G ⊆ normalizer (lieSpace hG) := by
  intro T ht
  refine ⟨ht.1, ?_⟩
  apply sandwich_lie_of_mapsTo (A := T) (C := T⁻¹) (S := G) (U := G) ht.2
  change T * 1 * T⁻¹ = 1
  rw [mul_one, T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht.1)]

theorem RationalGroup.bracket_mem_of_normalizes (hG : RationalGroup G) {H : Set (Mat r)}
    (h : H ⊆ groupNormalizer G) {A T : Mat r} (ha : A ∈ lie H) (ht : T ∈ lie G) :
    A * T - T * A ∈ lie G := by
  obtain ⟨u, he, hu, hd⟩ := ha
  have ha' : A ∈ lie (normalizer (lieSpace hG)) :=
    ⟨u, he, hu.mono fun _ hy => hG.groupNormalizer_le (h hy), hd⟩
  exact commutator_mem_of_lie_normalizer ha' ht

end ZilberPink.Coordinates
