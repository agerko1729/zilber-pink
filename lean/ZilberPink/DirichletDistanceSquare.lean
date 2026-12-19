import ZilberPink.DirichletDistancePair

/-!
# A sharp first derivative estimate for paired traces
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Matrix Hermitian
open scoped ComplexOrder
noncomputable section

variable {r : ℕ} {H K : Mat r}

def q (H K : Mat r) : ℝ := (H⁻¹ * K).trace.re + (K⁻¹ * H).trace.re

def diff (H K X : Mat r) : ℝ := pair H K 1 X - pair K H 1 X

def sq (H K X : Mat r) : ℝ := pair H K X X + pair K H X X

private theorem expansion (h : H.PosDef) (k : K.PosDef) (X : Mat r) (s t u : ℝ) :
    let Y := s • X + t • 1 + u • (K⁻¹ * H)
    pair H K Y Y = s^2 * pair H K X X + 2*s*t * pair H K 1 X + 2*s*u * X.trace.re +
      t^2 * (H⁻¹*K).trace.re + 2*t*u*r + u^2 * (K⁻¹*H).trace.re := by
  intro Y
  have he (Z : Mat r) : pair H K Y Z = s * pair H K X Z + t * pair H K 1 Z + u * Z.trace.re := by
    rw [pair_symm h k Y Z]
    simp only [Y,pair_add,pair_scale]
    rw [pair_symm h k Z X,pair_symm h k Z 1,pair_symm h k Z (K⁻¹*H),pair_ratio h k]
  have ht : (1 : Mat r).trace.re = (r:ℝ) := by simp
  nth_rw 2 [show Y = s • X + t • 1 + u • (K⁻¹ * H) from rfl]
  rw [pair_add,pair_add,pair_scale,pair_scale,pair_scale,he,he,he,
    pair_symm h k X 1,pair_symm h k X (K⁻¹*H),pair_symm h k 1 (K⁻¹*H),
    pair_ratio h k,pair_ratio h k,pair_one H K 1,mul_one,ht]
  ring

theorem gap_eq (h : H.PosDef) (k : K.PosDef) :
    q H K - 2*r = pair H K (1 - K⁻¹ * H) (1 - K⁻¹ * H) := by
  have he := expansion h k 1 0 1 (-1)
  simp only [zero_smul,one_smul,neg_one_smul,zero_add,← sub_eq_add_neg] at he
  rw [he,q]
  ring

theorem le_q (h : H.PosDef) (k : K.PosDef) : 2*(r:ℝ) ≤ q H K := by
  rw [← sub_nonneg,gap_eq h k]
  exact pair_nonneg h k _

theorem q_eq (h : H.PosDef) (k : K.PosDef) : q H K = 2*r ↔ H = K := by
  constructor
  · intro he
    have ht := pair_zero h k ((gap_eq h k).symm.trans (sub_eq_zero.mpr he))
    have hb : K⁻¹ * H = 1 := (sub_eq_zero.mp ht).symm
    calc
      H = K * (K⁻¹ * H) := by rw [← mul_assoc,mul_nonsing_inv _ (unitdet k),one_mul]
      _ = K := by rw [hb,mul_one]
  rintro rfl
  simp [q,nonsing_inv_mul _ (unitdet h),two_mul]

theorem cs (h : H.PosDef) (k : K.PosDef) (X : Mat r) (hp : 2*(r:ℝ) < q H K) :
    q H K * diff H K X ^ 2 ≤ (q H K ^ 2 - (2*(r:ℝ))^2) * sq H K X := by
  have he (s t u : ℝ) : 0 ≤ s^2 * sq H K X + 2*s*t * diff H K X +
      (t^2 + u^2) * q H K + 4*t*u*r := by
    have h₁ := pair_nonneg h k (s • X + t • 1 + u • (K⁻¹*H))
    have h₂ := pair_nonneg k h (s • X + (-t) • 1 + (-u) • (H⁻¹*K))
    rw [expansion h k X] at h₁
    rw [expansion k h X] at h₂
    unfold sq diff q
    linarith only [h₁,h₂]
  let Q := q H K
  let d := diff H K X
  let c := Q^2 - (2*(r:ℝ))^2
  have hc : 0 < c := sub_pos.mpr (pow_lt_pow_left₀ hp (by positivity) (by norm_num))
  have hh := he c (-Q*d) (2*r*d)
  apply le_of_mul_le_mul_left _ hc
  change c * (Q * d^2) ≤ c * (c * sq H K X)
  change 0 ≤ c^2 * sq H K X + 2*c*(-Q*d)*d + ((-Q*d)^2 + (2*r*d)^2)*Q + 4*(-Q*d)*(2*r*d)*r at hh
  unfold c at *
  linarith only [hh]

theorem sq_le (h : H.PosDef) (k : K.PosDef) (X : Mat r) : sq H K X ≤ q H K * pair K K X X := by
  have h₁ := pair_mul_le h k k X 1
  have h₂ := pair_mul_le k k h 1 X
  rw [mul_one,pair_one H K 1,mul_one] at h₁
  rw [one_mul,pair_one K H 1,mul_one] at h₂
  unfold sq q
  linarith only [h₁,h₂]

end
end ZilberPink.Energy.Dirichlet.TraceDistance
