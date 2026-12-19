import ZilberPink.AKSpan

/-!
# Transferring commutativity of a rational matrix commutant

A matrix centralizing a family over the rationals is spanned
by rational matrices centralizing that family. The comparison
fields need no common overfield or choice of embedding
between them.
-/

namespace ZilberPink.Arithmetic

variable {r : ℕ} {K F : Type*} [Field K] [Field F] [CharZero K] [CharZero F]

/-- The matrix commutant of the indicated family is commutative. -/
def CommutativeCommutant {I : Type*} (S : I → Square K r) : Prop :=
  ∀ A B, (∀ i, Commute A (S i)) → (∀ i, Commute B (S i)) → Commute A B

private def commuteSpace (B : Square K r) : Submodule K (Square K r) where
  carrier := {A | Commute A B}
  zero_mem' := (zero_mul B).trans (mul_zero B).symm
  add_mem' ha hb := ha.add_left hb
  smul_mem' c A ha := by
    change (c • A) * B = B * (c • A)
    rw [smul_mul_assoc, mul_smul_comm, ha.eq]

private theorem commute_functional {A : Square K r} {B : Square ℚ r}
    (h : Commute A (B.map (algebraMap ℚ K))) (f : K →ₗ[ℚ] ℚ) : Commute (A.map f) B := by
  have he (u : K) (a : ℚ) : f (u * algebraMap ℚ K a) = f u * a := by
    rw [mul_comm u, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have he' (a : ℚ) (u : K) : f (algebraMap ℚ K a * u) = a * f u := by
    rw [mul_comm, he, mul_comm]
  refine Matrix.ext fun i j => ?_
  simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, he, he'] using
    congrArg (fun M : Square K r => f (M i j)) h.eq

theorem CommutativeCommutant.change_field {I : Type*} (R : I → Square ℚ r)
    (h : CommutativeCommutant (fun i => (R i).map (algebraMap ℚ F))) :
    CommutativeCommutant (fun i => (R i).map (algebraMap ℚ K)) := by
  intro A B ha hb
  have he (f g : K →ₗ[ℚ] ℚ) : Commute (A.map f) (B.map g) := by
    let e := (algebraMap ℚ F).mapMatrix (m := Fin r)
    have ht : Commute (e (A.map f)) (e (B.map g)) :=
      h _ _ (fun i => (commute_functional (ha i) f).map e) (fun i => (commute_functional (hb i) g).map e)
    have hh : e (A.map f * B.map g) = e (B.map g * A.map f) := by rw [map_mul, map_mul, ht.eq]
    exact Matrix.ext fun i j => (algebraMap ℚ F).injective (congrFun (congrFun hh i) j)
  change A ∈ commuteSpace B
  refine matrix_mem_of_functionals fun f => ?_
  change Commute ((A.map f).map (algebraMap ℚ K)) B
  apply Commute.symm
  change B ∈ commuteSpace ((A.map f).map (algebraMap ℚ K))
  refine matrix_mem_of_functionals fun g => ?_
  exact (he f g).symm.map (algebraMap ℚ K).mapMatrix

theorem CommutativeCommutant.change_field_int {I : Type*} (R : I → Square ℤ r)
    (h : CommutativeCommutant (fun i => (R i).map (Int.castRingHom F))) :
    CommutativeCommutant (fun i => (R i).map (Int.castRingHom K)) := by
  let S := fun i => (R i).map (Int.castRingHom ℚ)
  have hf : (fun i => (S i).map (algebraMap ℚ F)) = (fun i => (R i).map (Int.castRingHom F)) := by
    ext i j k
    simp [S]
  have hk : (fun i => (S i).map (algebraMap ℚ K)) = (fun i => (R i).map (Int.castRingHom K)) := by
    ext i j k
    simp [S]
  rw [← hk]
  exact CommutativeCommutant.change_field S (hf.symm ▸ h)

end ZilberPink.Arithmetic
