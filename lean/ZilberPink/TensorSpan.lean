import ZilberPink.TransferCut
import ZilberPink.TensorMatrix
import ZilberPink.TorusCircle

/-!
# The span of the matrices of a tensor representation

A polynomial of bounded degree can be read on this representation
by a linear functional. The span over a group is stable under the
group, and changes of frame transport the span by left multiplication.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r : ℕ} (m : ℕ) (G : Set (Mat r))

/-- Linear span of the padded tensor matrices of the group. -/
noncomputable def hull : Submodule ℂ (Square r m) := Submodule.span ℂ (act m '' G)

theorem act_mem {T : Mat r} (h : T ∈ G) : act m T ∈ hull m G :=
  Submodule.subset_span ⟨_, h, rfl⟩

theorem invariant (hG : RationalGroup G) {T : Mat r} (h : T ∈ G)
    {X : Square r m} (hx : X ∈ hull m G) : act m T * X ∈ hull m G := by
  have he : hull m G ≤ (hull m G).comap (left (act m T)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨S, hs, rfl⟩
    change act m T * act m S ∈ hull m G
    rw [← act_mul]
    exact act_mem m G (hG.mul_mem _ h _ hs)
  exact he hx

/-- The same span written in the frame B on the left. -/
noncomputable def framed (B : Mat r) : Submodule ℂ (Square r m) :=
  (hull m G).comap (left (act m B))

theorem act_left_injective {T : Mat r} (h : T.det ≠ 0) :
    Function.Injective (left (act m T)) := by
  apply left_injective (C := act m T⁻¹)
  rw [← act_mul, T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h), act_one]

theorem transport_injective {B D T : Mat r} (hB : B.det ≠ 0) (hD : D.det ≠ 0) (ht : T.det ≠ 0) :
    Function.Injective (left (act m (D⁻¹ * T * B))) := by
  apply act_left_injective
  rw [Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero
    (isUnit_iff_ne_zero.mp (D.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hD))) ht) hB

theorem move (hG : RationalGroup G) {B D T : Mat r} (hD : D.det ≠ 0) (hT : T ∈ G)
    (X : Square r m) (hx : X ∈ framed m G B) :
    act m (D⁻¹ * T * B) * X ∈ framed m G D := by
  change act m D * (act m (D⁻¹ * T * B) * X) ∈ hull m G
  rw [← mul_assoc, ← act_mul, ← mul_assoc, ← mul_assoc, D.mul_nonsing_inv
    (isUnit_iff_ne_zero.mpr hD), one_mul, act_mul, mul_assoc]
  exact invariant m G hG hT hx

end ZilberPink.Coordinates.Tensor
