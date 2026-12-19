import ZilberPink.DirichletDistanceCoincidence

/-!
# Relative trace controls both the metric and its inverse
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Matrix Hermitian Filter
open scoped ComplexOrder Matrix.Norms.Frobenius Topology
noncomputable section

variable {r : ℕ} {H K : Mat r}

theorem norm_le_trace (h : H.PosDef) : ‖H‖ ≤ H.trace.re := by
  obtain ⟨A,_,rfl⟩ := exists_gram h
  rw [trace_mul_comm,← norm_sq,pow_two]
  simpa only [frobenius_norm_conjTranspose] using norm_mul_le Aᴴ A

theorem trace_le_relative (h : H.PosDef) (k : K.PosDef) : H.trace.re ≤ q H K * K.trace.re := by
  have he := pair_mul_le (Matrix.PosDef.one : (1 : Mat r).PosDef) k h 1 1
  have ht := pair_nonneg h k 1
  have hr : 0 ≤ K.trace.re := (norm_nonneg _).trans (norm_le_trace k)
  simp only [pair_one,mul_one,inv_one,one_mul] at he ht
  exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht) hr)

theorem norm_le_of_delta (hr : 0 < r) (h : H.PosDef) (k : K.PosDef) {C : ℝ} (hc : delta H K ≤ C) :
    ‖H‖ ≤ 2*r * Real.cosh C * K.trace.re ∧ ‖H⁻¹‖ ≤ 2*r * Real.cosh C * (K⁻¹).trace.re := by
  have ht {A B : Mat r} (a : A.PosDef) (b : B.PosDef) (he : q A B = q H K) :
      ‖A‖ ≤ 2*r * Real.cosh C * B.trace.re := by
    have hu := (norm_le_trace a).trans (trace_le_relative a b)
    rw [he] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (q_le_of_delta_le hr h k hc)
      ((norm_nonneg _).trans (norm_le_trace b)))
  refine ⟨ht h k rfl,ht h.inv k.inv ?_⟩
  simp only [q,nonsing_inv_nonsing_inv _ (unitdet h),nonsing_inv_nonsing_inv _ (unitdet k)]
  rw [trace_mul_comm H,trace_mul_comm K,add_comm]

theorem norm_tangent (h : H.PosDef) (X : Mat r) : ‖X‖^2 ≤ H.trace.re^2 * cartanSq H X := by
  obtain ⟨A,hA,rfl⟩ := exists_gram h
  let Y := (A⁻¹)ᴴ * X * A⁻¹
  have he : X = Aᴴ * Y * A := by
    rw [show Y = (A⁻¹)ᴴ * X * A⁻¹ from rfl,← mul_assoc Aᴴ,← mul_assoc Aᴴ,
      ← conjTranspose_mul,nonsing_inv_mul _ hA,conjTranspose_one,one_mul,mul_assoc,nonsing_inv_mul _ hA,mul_one]
  have h₁ : ‖X‖ ≤ ‖A‖ * ‖Y‖ * ‖A‖ := by
    rw [he]
    have hh := norm_mul_le Aᴴ Y
    rw [frobenius_norm_conjTranspose] at hh
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [cartanSq_gram hA,trace_mul_comm,← norm_sq]
  change ‖X‖^2 ≤ (‖A‖^2)^2 * frobeniusSq Y
  rw [frobeniusSq_trace,← norm_sq]
  calc
    _ ≤ (‖A‖ * ‖Y‖ * ‖A‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h₁ _
    _ = _ := by ring

end
end ZilberPink.Energy.Dirichlet.TraceDistance
