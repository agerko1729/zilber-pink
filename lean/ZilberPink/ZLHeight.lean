import ZilberPink.QTTest
import ZilberPink.HeightMinor

/-!
# Recovering logarithmic height bounds from a common denominator
-/

namespace ZilberPink.Separation

open MvPolynomial NumberField Precision
open scoped NumberField

private theorem integral_height {K : Type} [Field K] [NumberField K]
    {x : K} (hx : IsIntegral ℤ x) {B : ℕ} (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (2 : ℝ)^B) :
    HeightLE x B := by
  have hf (w : FinitePlace K) : max (w x) 1 = 1 := by
    rw [← w.norm_embedding_eq]
    let y : 𝓞 K := ⟨x,hx⟩
    exact max_eq_right (FinitePlace.norm_le_one K w.maximalIdeal y)
  have he (w : InfinitePlace K) : max (w x) 1 ≤ (2 : ℝ)^B := by
    rw [← w.norm_embedding_eq]
    exact max_le (h _) (one_le_pow₀ (by norm_num))
  have hp : Height.mulHeight₁ x ≤ (2 : ℝ)^(B * Module.finrank ℚ K) := by
    rw [NumberField.mulHeight₁_eq]
    simp only [hf,finprod_one,mul_one]
    rw [pow_mul,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun w _ =>
      pow_le_pow_left₀ (by positivity) (he w) _
  have := Real.log_le_log (Height.mulHeight₁_pos x) hp
  simpa only [HeightLE,Height.logHeight₁_eq_log_mulHeight₁,Real.log_pow,Nat.cast_mul] using this

theorem Clear.height {L : CoeffField} [NumberField L] {N D H : ℕ}
    {x : L} (h : Clear L N H (x : ℂ)) (hN : 0 < N) (hb : N ≤ 2^D) :
    HeightLE x (D + H + D) := by
  obtain ⟨w,he,hi,hw⟩ := h
  have : w = x := Subtype.ext he
  subst w
  have hn : (N : ℝ) ≤ 2^D := by exact_mod_cast hb
  have hm (σ : L →+* ℂ) : ‖σ (N : L)‖ ≤ (2 : ℝ)^D := by simpa using hn
  have ha : HeightLE ((N : L)*x) (D+H) := by
    apply integral_height hi
    intro σ
    rw [map_mul,norm_mul,pow_add]
    exact mul_le_mul (hm σ) (hw σ) (norm_nonneg _) (by positivity)
  have he : HeightLE (N : L)⁻¹ D := by
    rw [HeightLE,Height.logHeight₁_inv]
    exact integral_height (by simpa using isIntegral_algebraMap (A := L) (x := (N : ℤ))) hm
  have hne : (N : L) ≠ 0 := by exact_mod_cast hN.ne'
  have hh := ha.mul he
  rwa [mul_right_comm,mul_inv_cancel₀ hne,one_mul] at hh

theorem ClearPoly.exists_preimage {L : CoeffField} [NumberField L] {n N B : ℕ}
    {p : MvPolynomial (Fin n) ℂ} (h : ClearPoly L N B p) (hN : 0 < N) (hb : N ≤ 2^B) :
    ∃ q : MvPolynomial (Fin n) L, p = q.map (algebraMap L ℂ) ∧
      q.totalDegree = p.totalDegree ∧ CoeffHeight q (B+B+B) := by
  classical
  have hm (e) : ∃ x : L, (x : ℂ) = p.coeff e := by
    obtain ⟨x,hx,_⟩ := h e
    exact ⟨x,hx⟩
  choose x hx using hm
  let q := ∑ e ∈ p.support, monomial e (x e)
  have he : p = q.map (algebraMap L ℂ) := by
    simp only [q,map_sum,map_monomial]
    change p = ∑ e ∈ p.support, monomial e (x e : ℂ)
    simp only [hx,← p.as_sum]
  refine ⟨q,he,?_,fun e => ?_⟩
  · simp only [he,totalDegree,support_map_of_injective _ (algebraMap L ℂ).injective]
  have ht : ((q.coeff e : L) : ℂ) = p.coeff e := by rw [he,coeff_map]; rfl
  exact (ht.symm ▸ h e).height hN hb

end ZilberPink.Separation
