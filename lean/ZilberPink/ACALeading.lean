import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Zeros of a polynomial in a slowly growing parameter

All coefficients are holomorphic at zero. Away from zero, if the
parameter grows to infinity more slowly than every negative power,
zeros accumulating there force the whole coefficient germ to vanish.
-/

namespace ZilberPink.Coordinates.LogPolynomial

open Set Filter
open scoped Topology

variable {α : Type*} {l : Filter α} {t L : α → ℂ} {n : ℕ}

/-- The behavior of a logarithm on a sector as its argument tends to zero. -/
structure Growth (l : Filter α) (t L : α → ℂ) : Prop where
  zero : Tendsto t l (𝓝 0)
  ne : ∀ᶠ x in l, t x ≠ 0
  large : Tendsto (fun x => ‖L x‖) l atTop
  small : ∀ k : ℕ, Tendsto (fun x => t x * L x ^ k) l (𝓝 0)

private theorem eventually_large (h : Growth l t L) {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in l, ε ≤ ‖p.eval (L x)‖ := by
  rcases lt_or_ge 0 p.degree with hd | hd
  · exact ⟨1,zero_lt_one,(p.tendsto_norm_atTop hd h.large).eventually (eventually_ge_atTop 1)⟩
  have he := Polynomial.eq_C_of_degree_le_zero hd
  have hn : p.coeff 0 ≠ 0 := fun hz => hp (he.trans (by rw [hz,map_zero]))
  refine ⟨‖p.coeff 0‖,norm_pos_iff.mpr hn,Eventually.of_forall fun x => ?_⟩
  exact le_of_eq (congrArg norm ((congrArg (Polynomial.eval (L x)) he).trans Polynomial.eval_C).symm)

private theorem difference (h : Growth l t L) {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (k : ℕ) :
    Tendsto (fun x => (a (t x) - a 0) * L x ^ k) l (𝓝 0) := by
  have hd := (continuousAt_dslope_same.mpr ha.differentiableAt).tendsto.comp h.zero
  have ht := (h.small k).mul hd
  rw [zero_mul] at ht
  refine ht.congr' (Eventually.of_forall fun x => ?_)
  change t x * L x ^ k * (dslope a 0 ∘ t) x = (a (t x) - a 0) * L x ^ k
  rw [← sub_smul_dslope a 0 (t x),sub_zero,smul_eq_mul,Function.comp_apply,mul_right_comm]

theorem coefficients_zero (h : Growth l t L) {a : ℂ → Fin n → ℂ} (ha : AnalyticAt ℂ a 0)
    (he : ∃ᶠ x in l, ∑ i, a (t x) i * L x ^ (i : ℕ) = 0) : ∀ᶠ z in 𝓝 0, a z = 0 := by
  by_contra hn
  have ho : analyticOrderAt a 0 ≠ ⊤ := fun hz => hn (analyticOrderAt_eq_top.mp hz)
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ho
  obtain ⟨b,hb,hb₀,heq⟩ := ha.analyticOrderAt_eq_natCast.mp hm.symm
  let p := Polynomial.ofFn n (b 0)
  have hp : p ≠ 0 := fun hz => hb₀ (Polynomial.injective_ofFn n (hz.trans (map_zero _).symm))
  obtain ⟨ε,hε,hp⟩ := eventually_large h hp
  have hev (w : ℂ) : p.eval w = ∑ i, b 0 i * w ^ (i : ℕ) := by
    simp only [p,Polynomial.ofFn_eq_sum_monomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  have ht : Tendsto (fun x => ∑ i, (b (t x) i - b 0 i) * L x ^ (i : ℕ)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => difference h (analyticAt_pi_iff.mp hb i) (i : ℕ))
  obtain ⟨x,hz,hb',hn,hp,hd⟩ := (he.and_eventually
    ((h.zero.eventually heq).and (h.ne.and (hp.and (ht.eventually (Metric.ball_mem_nhds _ hε)))))).exists
  simp only [hb',sub_zero,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn)
  simp only [dist_zero_right,sub_mul,Finset.sum_sub_distrib,hz',zero_sub,norm_neg,← hev] at hd
  exact hp.not_gt hd

end ZilberPink.Coordinates.LogPolynomial
