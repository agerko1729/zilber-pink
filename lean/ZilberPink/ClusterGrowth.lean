import ZilberPink.ClusterDisc

/-!
# A high power with a controlled perturbation

The bound is relative to the radius raised to
the multiplicity. It applies also on the annulus
used to count nearby projected conjugates.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section

def model (m N : ℕ) (t : ℂ) (B : ℝ) : Polynomial ℂ :=
  (X-C t)^N * (X^((m+1)*N)-C ((B^12:ℝ):ℂ))

theorem model_degree (m N : ℕ) (hn : 0 < N) (t : ℂ) (B : ℝ) :
    (model m N t B).Monic ∧ (model m N t B).natDegree = (m+2)*N := by
  have hl : (C ((B^12:ℝ):ℂ)).natDegree < (X^((m+1)*N) : Polynomial ℂ).natDegree := by
    rw [natDegree_C,natDegree_X_pow]
    positivity
  have h₁ := (monic_X_sub_C t).pow N
  have h₂ := (monic_X_pow ((m+1)*N)).sub_of_left (degree_lt_degree hl)
  refine ⟨h₁.mul h₂,?_⟩
  rw [model,natDegree_mul h₁.ne_zero h₂.ne_zero,natDegree_pow,natDegree_X_sub_C,
    natDegree_sub_eq_left_of_natDegree_lt hl,natDegree_X_pow]
  ring

variable {m N : ℕ} {t z : ℂ} {A s : ℝ} (h : Majorant (m+2) t A) (hn : 0 < N)

structure ErrorTerm (m N : ℕ) (A : ℝ) (a : Polynomial ℂ) : Prop where
  degree : a.natDegree ≤ (m+2)*N
  coeff : Bounds (A^N) 1 a

include h hn

private theorem error_bound {f a : Polynomial ℂ} (ha : ErrorTerm m N A a)
    (hz : ‖z‖ ≤ 1+‖t‖) (hf : ‖f.eval z‖ ≤ A^5*s) :
    ‖(a*f^N).eval z‖ ≤ (A^N)^8*s^N := by
  rw [eval_mul,eval_pow,norm_mul,norm_pow]
  have hh := ha.coeff.eval (times h hn) ha.degree hz
  have hv := pow_le_pow_left₀ (norm_nonneg _) hf N
  have hb : 0 < A := h.pos
  refine (mul_le_mul hh hv (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,pow_right_comm A 5 N,← mul_assoc,← pow_add]

theorem norm_bound {p a b f g : Polynomial ℂ} (ha : ErrorTerm m N A a) (hb : ErrorTerm m N A b)
    (hp : p = model m N t (A^N) + (a*f^N+b*g^N))
    (hz : ‖z‖ ≤ 1+‖t‖) (hz' : ‖z-t‖ ≤ s)
    (hf : ‖f.eval z‖ ≤ A^5*s) (hg : ‖g.eval z‖ ≤ A^5*s) :
    |‖p.eval z‖ - (A^12*‖z-t‖)^N| ≤ (A^12*s)^N/2 := by
  let B := A^N
  have hB := times h hn
  have hpos : 0 < B := hB.pos
  have hs : 0 ≤ s := (norm_nonneg _).trans hz'
  let v := -(z-t)^N*((B^12:ℝ):ℂ)
  have hv : ‖v‖ = (A^12*‖z-t‖)^N := by
    unfold v
    rw [norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      mul_pow,pow_right_comm A 12 N,mul_comm]
  rw [← hv]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have he : p.eval z - v = (z-t)^N*z^((m+1)*N) + ((a*f^N).eval z + (b*g^N).eval z) := by
    rw [hp,eval_add,eval_add,model,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_sub,eval_pow,eval_X,eval_C]
    unfold v B
    ring
  have hw : ‖(z-t)^N*z^((m+1)*N)‖ ≤ s^N*B := by
    rw [norm_mul,norm_pow,norm_pow]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz' _) ?_ (by positivity) (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) hz _).trans ?_
    exact (pow_le_pow_right₀ (by linarith [norm_nonneg t]) (Nat.mul_le_mul_right N (by omega))).trans hB.disk
  have hh : B + (B^8+B^8) ≤ B^12/2 := by
    have h₁ : B ≤ B^8 := le_self_pow₀ hB.one (by decide)
    have h₂ : 8*B^8 ≤ B^9 := by
      rw [pow_succ' B 8]
      exact mul_le_mul_of_nonneg_right hB.large (by positivity)
    have h₃ : B^9 ≤ B^12 := pow_le_pow_right₀ hB.one (by decide)
    linarith
  rw [he]
  calc
    _ ≤ s^N*B + (B^8*s^N+B^8*s^N) := (norm_add_le _ _).trans (add_le_add hw
      ((norm_add_le _ _).trans (add_le_add (error_bound h hn ha hz hf) (error_bound h hn hb hz hg))))
    _ = (B+(B^8+B^8))*s^N := by ring
    _ ≤ (B^12/2)*s^N := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [mul_pow,pow_right_comm A 12 N]; unfold B; ring

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
