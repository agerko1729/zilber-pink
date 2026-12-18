import ZilberPink.DetectorTransport
import ZilberPink.Twist

/-!
# Balanced tensors and the Hodge summand of type (0, 0)

A tensor supported in circle weight zero has only degrees of even
total Hodge weight. This support condition survives changes of
frame. On such tensors, restriction to the twisted representation
is injective and detects the balanced condition exactly.
-/

namespace ZilberPink.Coordinates.Twist

open Tensor

variable {r m k : ℕ}

/-- The tensor has no coordinates of odd total Hodge weight. -/
def Supported (w : ℤ) (v : Word r m k → ℂ) : Prop :=
  ∀ s, v s ≠ 0 → (degree s : ℤ) * w % 2 = 0

variable {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {u v : Word r m k → ℂ}

theorem supported_mulVec (A : Mat r) (h : Supported w v) :
    Supported w ((rho m k A).mulVec v) := by
  intro s hs
  by_contra hn
  apply hs
  change (∑ t, rho m k A s t * v t) = 0
  apply Finset.sum_eq_zero
  intro t _
  by_contra ht
  apply hn
  rw [degree_eq_of_rho_ne_zero (left_ne_zero_of_mul ht)]
  exact h t (right_ne_zero_of_mul ht)

theorem supported_of_balanced (hB : B.det ≠ 0) (hv : Balanced w a B v) : Supported w v := by
  have hu : Supported w ((rho m k B⁻¹).mulVec v) := by
    intro s hs
    have he : weight w a s = 0 := by
      by_contra hn
      exact hs (hv s hn)
    rw [weight_eq] at he
    omega
  have h := supported_mulVec B hu
  rwa [Matrix.mulVec_mulVec, ← rho_mul, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),
    rho_one, Matrix.one_mulVec] at h

/-- Restriction loses no information on tensors of even total weight. -/
theorem proj_inj (hu : Supported w u) (hv : Supported w v)
    (he : proj m k w u = proj m k w v) : u = v := by
  funext s
  by_cases h : (degree s : ℤ) * w % 2 = 0
  · obtain ⟨i, rfl⟩ := (mem_range_idx m k w).mpr h
    exact congrFun he i
  · have hz (z : Word r m k → ℂ) (hs : Supported w z) : z s = 0 := by
      by_contra hn
      exact h (hs s hn)
    rw [hz u hu, hz v hv]

/-- On the retained degrees, the type (0, 0) condition after the
Tate twist recovers equal Hodge indices in every degree. -/
theorem balanced_iff_piece (hB : B.det ≠ 0) (hs : Supported w v) :
    Balanced w a B v ↔ proj m k w v ∈ piece (tag m k w a) (rep m k w B) 0 := by
  let z := (rho m k B⁻¹).mulVec v
  constructor
  · intro h
    refine ⟨proj m k w z, ?_, ?_⟩
    · intro i hi
      change tag m k w a i ≠ 0 at hi
      apply h
      rw [← tag_eq]
      omega
    · unfold z
      rw [rep_mulVec, Matrix.mulVec_mulVec, ← rho_mul, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),
        rho_one, Matrix.one_mulVec]
  · rintro ⟨y, hy, he⟩ s hn
    have he' : proj m k w z = y := by
      unfold z
      rw [← rep_mulVec, ← he, Matrix.mulVec_mulVec, ← rep_mul,
        B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), rep_one, Matrix.one_mulVec]
    by_contra hz
    have hr := supported_mulVec B⁻¹ hs s hz
    obtain ⟨i, rfl⟩ := (mem_range_idx m k w).mpr hr
    rw [← tag_eq] at hn
    exact hz ((congrFun he' i).trans (hy i (show tag m k w a i ≠ 0 by omega)))

end ZilberPink.Coordinates.Twist
