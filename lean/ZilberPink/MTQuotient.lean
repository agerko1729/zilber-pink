import ZilberPink.TorusOperator

/-!
# Rational quotients of Hodge structures in coordinates

A rational right inverse presents the quotient in fixed bases.
No Hodge compatibility is required of this choice of section.
-/

namespace ZilberPink.Coordinates

structure MTQuotient (r s : ℕ) where
  q : Matrix (Fin s) (Fin r) ℂ
  sectionMap : Matrix (Fin r) (Fin s) ℂ
  right_inv : q * sectionMap = 1
  rational_q : ∀ σ : ℂ ≃+* ℂ, q.map σ = q
  rational_section : ∀ σ : ℂ ≃+* ℂ, sectionMap.map σ = sectionMap

namespace MTQuotient

variable {r s : ℕ} (P : MTQuotient r s)

/-- On endomorphisms preserving the kernel this is the induced
endomorphism on the quotient. -/
noncomputable def l : Mat r →ₗ[ℂ] Mat s where
  toFun A := P.q * A * P.sectionMap
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

def Respects (A : Mat r) : Prop := P.q * A = P.l A * P.q

def Compatible (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (b : Fin s → ℤ) (C : Mat s) : Prop :=
  ∀ z : ℂ, z ≠ 0 → P.q * torusOperator w a B z = torusOperator w b C z * P.q

theorem l_apply (A : Mat r) : P.l A = P.q * A * P.sectionMap := rfl

@[simp] theorem l_one : P.l 1 = 1 := by rw [l_apply, Matrix.mul_one, P.right_inv]

theorem respects_one : P.Respects 1 := by simp [Respects]

theorem l_eq {A : Mat r} {B : Mat s} (h : P.q * A = B * P.q) : P.l A = B := by
  rw [l_apply, h, Matrix.mul_assoc, P.right_inv, Matrix.mul_one]

theorem l_mul {A : Mat r} (hA : P.Respects A) (B : Mat r) : P.l (A * B) = P.l A * P.l B := by
  rw [l_apply, ← Matrix.mul_assoc P.q, hA, l_apply P B]
  simp only [Matrix.mul_assoc]

variable {P} {A B : Mat r} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {C : Mat s}

theorem Respects.mul (hA : P.Respects A) (hB : P.Respects B) : P.Respects (A * B) := by
  unfold Respects
  rw [P.l_mul hA, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]

theorem Compatible.l_torusOperator (h : P.Compatible w a B b C) {z : ℂ} (hz : z ≠ 0) :
    P.l (torusOperator w a B z) = torusOperator w b C z :=
  P.l_eq (h z hz)

theorem Compatible.respects_torusOperator (h : P.Compatible w a B b C) {z : ℂ} (hz : z ≠ 0) :
    P.Respects (torusOperator w a B z) := by
  rw [Respects, h.l_torusOperator hz, h z hz]

end MTQuotient
end ZilberPink.Coordinates
