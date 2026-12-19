import ZilberPink.FAProjector

/-!
# Capping a diagonal operator at a filtration index

The capped operator is scalar on the upper step. Its difference
from the original operator vanishes on the opposite step.
-/

namespace ZilberPink.Coordinates.WeilHarmonic

open Matrix SplitAnalytic

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {v : Vec r}

def cap (s : ℤ → ℂ) (p q : ℤ) : ℂ := s (min p q)

theorem cap_step (hB : B.det ≠ 0) (s : ℤ → ℂ) (hv : v ∈ step a B p) :
    (op a B (cap s p)).mulVec v = s p • v := by
  obtain ⟨u,hu,rfl⟩ := hv
  rw [mulVec_mulVec,← mulVec_smul]
  ext i
  simp only [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  change (op a B (cap s p) * B) i j * u j = B i j * (s p * u j)
  by_cases hj : p ≤ a j
  · rw [op_columns a B hB,cap,min_eq_left hj,mul_assoc]
  rw [hu j hj,mul_zero,mul_zero,mul_zero]

theorem cap_opposite (hB : Polarized w a Q B) (s : ℤ → ℂ) (hv : v ∈ step a B (w-p)) :
    (op a B (cap s p)).mulVec (star v) = (op a B s).mulVec (star v) := by
  obtain ⟨u,hu,rfl⟩ := hv
  let C := B.map (starRingEnd ℂ)
  have hc : star (B.mulVec u) = C.mulVec (star u) := funext fun i => (starRingEnd ℂ).map_mulVec B u i
  rw [hc,mulVec_mulVec,mulVec_mulVec]
  ext i
  simp only [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  change (op a B (cap s p) * C) i j * star (u j) = (op a B s * C) i j * star (u j)
  by_cases hj : w-p ≤ a j
  · have he := hB.realForm _ _ (column_in_piece a B j)
    have ht (t : ℤ → ℂ) : (op a B t * C) i j = t (w-a j) * C i j :=
      congrFun ((column_action_iff a B _ t).mp (op_columns a B hB.basis t) _ _ he) i
    rw [ht,ht,cap,min_eq_right (by omega)]
  rw [hu j hj,star_zero,mul_zero,mul_zero]

theorem cap_defect (hB : B.det ≠ 0) (s : ℤ → ℂ) (hv : v ∈ step a B (p-1)) :
    s p • v - (op a B (cap s p)).mulVec v =
      (s p - s (p-1)) • hodgeComponent a B v (p-1) := by
  let u := hodgeComponent a B v (p-1)
  let t := (projector a B p).mulVec v
  have he : u + t = v := by
    dsimp only [u,t]
    rw [FixedPart.component_eq,sub_add_cancel,projector_fixes a B hB _ hv,sub_add_cancel]
  have hu : (op a B (cap s p)).mulVec u = s (p-1) • u := by
    rw [(column_action_iff a B _ _).mp (op_columns a B hB (cap s p)) _ _
      (show u ∈ piece a B (p-1) from hodgeComponent_mem ..),cap,min_eq_right (by omega)]
  have ht : (op a B (cap s p)).mulVec t = s p • t := cap_step hB s (FixedPart.projection_mem ..)
  change _ = _ • u
  rw [← he,mulVec_add,hu,ht,smul_add,sub_smul]
  abel

end ZilberPink.Coordinates.WeilHarmonic
