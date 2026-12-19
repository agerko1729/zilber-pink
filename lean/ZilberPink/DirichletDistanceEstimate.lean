import ZilberPink.DirichletDistanceRate
import ZilberPink.DirichletDistanceScalar

/-!
# Distance comparison away from coincidence

The scalar is the inverse hyperbolic cosine of the
average relative trace, taken in both directions.
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Matrix Hermitian Comparison Filter
open scoped ComplexOrder Matrix.Norms.Frobenius Topology
noncomputable section

variable {r : ℕ} {H K : ℂ → Mat r} {z : ℂ}

def delta (A B : Mat r) : ℝ := Real.arcosh (q A B / (2*r))

theorem delta_nonneg {A B : Mat r} (hr : 0 < r) (h : A.PosDef) (k : B.PosDef) : 0 ≤ delta A B :=
  Real.arcosh_nonneg ((one_le_div (by positivity)).mpr (le_q h k))

theorem delta_eq {A B : Mat r} (hr : 0 < r) (h : A.PosDef) (k : B.PosDef) :
    delta A B = 0 ↔ A = B := by
  have hp : 0 < 2*(r:ℝ) := by positivity
  rw [delta,Real.arcosh_eq_zero_iff ((one_le_div hp).mpr (le_q h k)),div_eq_one_iff_eq hp.ne',q_eq h k]

theorem lap_Q (h : MetricGerm H z) (k : MetricGerm K z) :
    Weak.lap (Q H K) z = sq (H z) (K z) (gapVel H K 1 z) + sq (H z) (K z) (gapVel H K Complex.I z) +
      diff (H z) (K z) (tension K z - tension H z) := by
  have hv (v : ℂ) : gapVel K H v z = -gapVel H K v z := by simp [gapVel,neg_sub]
  have he (X : Mat r) : pair (K z) (H z) (-X) (-X) = pair (K z) (H z) X X := by
    simp only [pair,conjTranspose_neg,mul_neg,neg_mul,neg_neg]
  have hl := lap_linear (smooth_part h k) (smooth_part k h) 1
  rw [one_smul,one_mul] at hl
  rw [Q,hl,lap_part h k,lap_part k h,hv,hv,he,he]
  simp only [sq,diff,ratio,Pi.mul_apply,Pi.inv_apply,pair_one,mul_sub,trace_sub,Complex.sub_re]
  ring

theorem tension_bound {A B : Mat r} (h : A.PosDef) (k : B.PosDef) (hp : 2*(r:ℝ) < q A B)
    (T : Mat r) {b : ℝ} (hb : pair B B T T ≤ b^2) :
    diff A B T ^ 2 ≤ (q A B ^ 2 - (2*(r:ℝ))^2) * b^2 := by
  have hq : 0 < q A B := (by positivity : 0 ≤ 2*(r:ℝ)).trans_lt hp
  have hl : 0 ≤ q A B ^ 2 - (2*(r:ℝ))^2 := sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hp.le 2)
  have hu := (sq_le h k T).trans (mul_le_mul_of_nonneg_left hb hq.le)
  apply le_of_mul_le_mul_left _ hq
  calc
    _ ≤ _ := cs h k T hp
    _ ≤ (q A B ^ 2 - (2*(r:ℝ))^2) * (q A B * b^2) := mul_le_mul_of_nonneg_left hu hl
    _ = _ := by ring

theorem lap_delta (hr : 0 < r) (h : MetricGerm H z) (k : MetricGerm K z)
    (hh : tension H z = 0) (hne : H z ≠ K z) {b : ℝ} (hb : 0 ≤ b)
    (ht : pair (K z) (K z) (tension K z) (tension K z) ≤ b^2) :
    Smooth (fun x => delta (H x) (K x)) z ∧ -b ≤ Weak.lap (fun x => delta (H x) (K x)) z := by
  have hp := h.positive.self_of_nhds
  have kp := k.positive.self_of_nhds
  have ha : 0 < 2*(r:ℝ) := by positivity
  have hq : 2*(r:ℝ) < Q H K z := (le_q hp kp).lt_of_ne' fun he => hne ((q_eq hp kp).mp he)
  have hL := lap_Q h k
  rw [hh,sub_zero] at hL
  have hv (v : ℂ) : Q H K z * D v (Q H K) z ^ 2 ≤
      (Q H K z ^ 2 - (2*(r:ℝ))^2) * sq (H z) (K z) (gapVel H K v z) := by
    rw [d_Q h k v]
    exact cs hp kp _ hq
  have hN := add_le_add (hv 1) (hv Complex.I)
  rw [← mul_add,← mul_add] at hN
  exact ⟨smooth_potential (smooth_Q h k) ha hq,
    lap_potential (smooth_Q h k) ha hq hb hL hN (tension_bound hp kp hq _ ht)⟩

end
end ZilberPink.Energy.Dirichlet.TraceDistance
