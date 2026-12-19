import ZilberPink.DirichletConnection

/-!
# Covariant differentiation of invariant scalar pairings
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {x : E} {H F G : E → Mat r}

def trPair (A B : Mat r) : ℂ := (A * B).trace

theorem trPair_comm (A B : Mat r) : trPair A B = trPair B A := trace_mul_comm A B

theorem trPair_add (A B C : Mat r) : trPair A (B+C) = trPair A B + trPair A C := by simp [trPair,mul_add]
theorem trPair_sub (A B C : Mat r) : trPair A (B-C) = trPair A B - trPair A C := by simp [trPair,mul_sub]
theorem trPair_smul (a : ℂ) (A B : Mat r) : trPair A (a • B) = a * trPair A B := by simp [trPair]
@[simp] theorem trPair_zero (A : Mat r) : trPair A 0 = 0 := by simp [trPair]
@[simp] theorem zero_trPair (A : Mat r) : trPair 0 A = 0 := by simp [trPair]

theorem trPair_bracket (A B C : Mat r) : trPair (bracket A B) C = trPair A (bracket B C) := by
  simp only [trPair,bracket,sub_mul,mul_sub,trace_sub,mul_assoc]
  rw [trace_mul_comm B (A*C),mul_assoc]

def current (F G : E → Mat r) (x : E) := trPair (F x) (G x)

private def trL (r : ℕ) : Mat r →L[ℝ] ℂ := (traceLinearMap (Fin r) ℝ ℂ).toContinuousLinearMap

theorem Smooth.current (hf : Smooth F x) (hg : Smooth G x) : Smooth (current F G) x :=
  (hf.mul hg).mono fun _ h => (trL r).contDiff.contDiffAt.comp _ h

theorem W_trace (v : E × E) (hf : Smooth F x) : W v (fun y => (F y).trace) x = (W v F x).trace := by
  have hd (a : E) : D a (fun y => (F y).trace) x = (D a F x).trace := by
    change fderiv ℝ (trL r ∘ F) x a = _
    rw [((trL r).hasFDerivAt.comp x hf.diff.hasFDerivAt).fderiv]
    rfl
  simp only [W,Pi.add_apply,Pi.smul_apply,hd,trace_add,trace_smul]

theorem W_current (H : E → Mat r) (v : E × E) (hf : Smooth F x) (hg : Smooth G x) :
    W v (current F G) x = trPair (cov H v F x) (G x) + trPair (F x) (cov H v G x) := by
  change W v (fun y => ((F * G) y).trace) x = _
  rw [W_trace v (hf.mul hg),W_mul v hf hg]
  simp only [cov_apply,trPair,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,
    trace_add,trace_sub,trace_smul,mul_assoc,smul_eq_mul]
  rw [trace_mul_comm (speed H v x) (F x * G x),mul_assoc]
  ring

variable (h : MetricGerm H x) (u v w : E × E)

include h in
theorem W_speed_current :
    W u (current (speed H v) (speed H w)) x =
      trPair (cov H v (speed H u) x) (speed H w x) + trPair (speed H v x) (cov H w (speed H u) x) := by
  rw [W_current H u (h.speed v) (h.speed w),torsion h u v,torsion h u w]

include h in
theorem W_speed_sq :
    W u (current (speed H v) (speed H v)) x = 2 * trPair (speed H v x) (cov H v (speed H u) x) := by
  rw [W_speed_current h,trPair_comm (cov H v (speed H u) x)]
  ring

include h in
theorem W_speed_current_expand :
    W u (current (speed H v) (speed H w)) x =
      2 * trPair (speed H v x) (cov H w (speed H u) x) +
      W v (current (speed H u) (speed H w)) x - W w (current (speed H v) (speed H u)) x := by
  rw [W_speed_current h,W_current H v (h.speed u) (h.speed w),W_current H w (h.speed v) (h.speed u),
    torsion h w v,trPair_comm (cov H v (speed H w) x)]
  ring

end
end ZilberPink.Energy.Dirichlet
