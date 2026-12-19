import ZilberPink.AVOrthogonal

/-!
# Changing coordinates on a saturated lattice

Two integral embeddings with integral left inverses and
the same complex span give mutually inverse integral
changes of basis on that span.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

variable {r s t : ℕ} (E : IntegralEmbedding r s) (F : IntegralEmbedding r t)

theorem integral_project_inclusion (h : E.space ≤ F.space) : F.entry * F.retract * E.entry = E.entry := by
  have he : (F.entry * F.retract * E.entry).map (Int.castRingHom ℂ) = E.A := by
    rw [Matrix.map_mul, Matrix.map_mul]
    exact E.project_inclusion F h
  exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun he i) j)

def basisChange (h : E.space = F.space) : IntegralEmbedding t s where
  entry := F.retract * E.entry
  retract := E.retract * F.entry
  left_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc F.entry, E.integral_project_inclusion F h.le, E.left_inv]

variable {E F} (h : E.space = F.space)

theorem basisChange_right_inv : (E.basisChange F h).entry * (E.basisChange F h).retract = 1 :=
  (F.basisChange E h.symm).left_inv

theorem basisChange_entry : F.entry * (E.basisChange F h).entry = E.entry := by
  change F.entry * (F.retract * E.entry) = E.entry
  rw [← Matrix.mul_assoc, E.integral_project_inclusion F h.le]

theorem basisChange_A : F.A * (E.basisChange F h).A = E.A := by
  rw [A, A, ← Matrix.map_mul, basisChange_entry h]
  rfl

theorem basisChange_compatible {a : Fin r → ℤ} {b : Fin s → ℤ} {c : Fin t → ℤ}
    {C : Mat r} {D : Mat s} {B : Mat t} (he : E.Compatible a C b D) (hf : F.Compatible a C c B) :
    (E.basisChange F h).Compatible c B b D := by
  intro z hz
  let K := (E.basisChange F h).A
  have hk : F.A * K = E.A := basisChange_A h
  have hh : F.A * (K * torusOperator 0 b D z) = F.A * (torusOperator 0 c B z * K) := by
    rw [← Matrix.mul_assoc, hk, he z hz, ← Matrix.mul_assoc, hf z hz, Matrix.mul_assoc, hk]
  simpa only [← Matrix.mul_assoc, F.LA, Matrix.one_mul] using congrArg (fun A => F.L * A) hh

theorem basisChange_transition {E' : IntegralEmbedding r s} {F' : IntegralEmbedding r t} (h' : E'.space = F'.space)
    {C : Matrix (Fin r) (Fin r) ℤ} {D : Matrix (Fin s) (Fin s) ℤ} {B : Matrix (Fin t) (Fin t) ℤ}
    (he : E.entry * D = C * E'.entry) (hf : F.entry * B = C * F'.entry) :
    (E.basisChange F h).entry * D = B * (E'.basisChange F' h').entry := by
  have hh : F.entry * ((E.basisChange F h).entry * D) = F.entry * (B * (E'.basisChange F' h').entry) := by
    rw [← Matrix.mul_assoc, basisChange_entry h, he, ← Matrix.mul_assoc, hf, Matrix.mul_assoc, basisChange_entry h']
  simpa only [← Matrix.mul_assoc, F.left_inv, Matrix.one_mul] using congrArg (fun A => F.retract * A) hh

end ZilberPink.Coordinates.IntegralEmbedding
