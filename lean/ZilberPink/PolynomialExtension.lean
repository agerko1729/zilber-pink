import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros
import ZilberPink.FiniteProjection

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

private theorem extends_on_line {f p : ℂ → ℂ} {b : ℂ → ℝ} (hp : AnalyticOnNhd ℂ p univ)
    (hp₀ : p 0 ≠ 0) (ha : ∀ z, p z ≠ 0 → AnalyticAt ℂ f z)
    (hc : Continuous b) (hb : ∀ z, p z ≠ 0 → ‖f z‖ ≤ b z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, p z ≠ 0 → g z = f z) ∧ ∀ z, ‖g z‖ ≤ b z := by
  let g := fun z => if p z = 0 then limUnder (𝓝[≠] z) f else f z
  have heq (z) (h : p z ≠ 0) : g z = f z := if_neg h
  have hreg (z) (h : p z ≠ 0) : DifferentiableAt ℂ g z := by
    have he : f =ᶠ[𝓝 z] g := ((hp z (mem_univ _)).continuousAt.eventually_ne h).mono
      fun v hv => (heq v hv).symm
    exact ((ha z h).congr he).differentiableAt
  have hn (z) : ∀ᶠ v in 𝓝[≠] z, p v ≠ 0 := by
    apply (hp z (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hz
    exact hp₀ (hp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ z) hz (mem_univ 0))
  have hd : Differentiable ℂ g := by
    intro z
    by_cases h : p z = 0
    · let S := {v | (v ≠ z → p v ≠ 0) ∧ b v < b z + 1}
      have hS : S ∈ 𝓝 z :=
        (eventually_nhdsWithin_iff.mp (hn z)).and (hc.continuousAt.eventually_lt_const (lt_add_one _))
      have hdiff : DifferentiableOn ℂ f (S \ {z}) :=
        fun v hv => (ha v (hv.1.1 hv.2)).differentiableAt.differentiableWithinAt
      have hbd : BddAbove ((norm ∘ f) '' (S \ {z})) := by
        refine ⟨b z + 1, ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        exact (hb v (hv.1.1 hv.2)).trans hv.1.2.le
      have hg := Complex.differentiableOn_update_limUnder_of_bddAbove hS hdiff hbd
      apply (hg.differentiableAt hS).congr_of_eventuallyEq
      filter_upwards [hS] with v hv
      by_cases hvz : v = z
      · subst v
        simp [g, h]
      · simp [hvz, heq v (hv.1 hvz)]
    · exact hreg z h
  refine ⟨g, hd, heq, fun z => ?_⟩
  by_contra! hh
  have hlt := hc.continuousAt.eventually_lt (hd z).continuousAt.norm hh
  obtain ⟨v, hv, he⟩ := ((hn z).and (hlt.filter_mono nhdsWithin_le_nhds)).exists
  rw [heq v hv] at he
  exact he.not_ge (hb v hv)

private theorem iteratedDeriv_eq_zero_of_growth {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {N m : ℕ} {C : ℝ} (hm : N < m) (hb : ∀ z, 1 ≤ ‖z‖ → ‖g z‖ ≤ C * ‖z‖ ^ N) :
    iteratedDeriv m g 0 = 0 := by
  by_contra hn
  have hd : 0 < ‖iteratedDeriv m g 0‖ := norm_pos_iff.mpr hn
  let R := max 1 ((m.factorial * C) / ‖iteratedDeriv m g 0‖ + 1)
  have hR : 1 ≤ R := le_max_left _ _
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have he : ‖iteratedDeriv m g 0‖ ≤ m.factorial * (C * R ^ N) / R ^ m := by
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hRp hg.diffContOnCl ?_
    intro z hz
    rw [← mem_sphere_zero_iff_norm.mp hz]
    exact hb z (by rwa [mem_sphere_zero_iff_norm.mp hz])
  have hc : ‖iteratedDeriv m g 0‖ * R ^ (N + 1) ≤ m.factorial * (C * R ^ N) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hm) hd.le).trans ((le_div_iff₀ (pow_pos hRp m)).mp he)
  rw [pow_succ', ← mul_assoc, ← mul_assoc] at hc
  have hl := le_of_mul_le_mul_right hc (pow_pos hRp N)
  have hh : (m.factorial * C) / ‖iteratedDeriv m g 0‖ < R :=
    (lt_add_one _).trans_le (le_max_right _ _)
  rw [div_lt_iff₀ hd, mul_comm R] at hh
  exact hh.not_ge hl

variable {d : ℕ}

private theorem exists_polynomial_diag (m : ℕ)
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin m => Vec d) ℂ) (a : Vec d) :
    ∃ q : Pol d, ∀ x, T (fun _ => x - a) = MvPolynomial.eval x q := by
  classical
  let e := Pi.basisFun ℂ (Fin d)
  let q := ∑ j : Fin m → Fin d,
    (∏ i, (MvPolynomial.X (j i) - MvPolynomial.C (a (j i)))) * MvPolynomial.C (T (fun i => e (j i)))
  refine ⟨q, fun x => ?_⟩
  have he : ∑ i, (x i - a i) • e i = x - a := by
    simpa only [e, Pi.basisFun_repr, Pi.sub_apply] using e.sum_repr (x - a)
  have ht := T.toMultilinearMap.map_sum (fun (_ : Fin m) (i : Fin d) => (x i - a i) • e i)
  simp only [he] at ht
  change T.toMultilinearMap (fun _ => x - a) = _
  rw [ht]
  simp only [q, map_sum, map_mul, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact T.toMultilinearMap.map_smul_univ _ _

private theorem line_factorial {f : Vec d → ℂ} {a v : Vec d} {P : FormalMultilinearSeries ℂ (Vec d) ℂ}
    (hf : HasFPowerSeriesAt f P a) {g : ℂ → ℂ} (he : (fun z => f (a + z • v)) =ᶠ[𝓝 0] g) (m : ℕ) :
    (m.factorial : ℂ) * P m (fun _ => v) = iteratedDeriv m g 0 := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hp : HasFPowerSeriesAt (fun y => f (a + y)) P (L 0) := by
    simpa only [map_zero, sub_neg_eq_add, add_neg_cancel, add_comm _ a] using hf.comp_sub (-a)
  obtain ⟨r, hr⟩ := (hp.compContinuousLinearMap.congr he)
  have h := hr.factorial_smul 1 m
  change m.factorial • P m (fun _ => (1 : ℂ) • v) = iteratedDeriv m g 0 at h
  simpa only [one_smul, nsmul_eq_mul] using h

/-- A holomorphic function on a principal open satisfying a polynomial
bound on the whole open agrees there with a polynomial. The bound
controls the omitted points as well as growth at infinity. -/
theorem exists_polynomial_of_growth {p : Pol d} {f : Vec d → ℂ}
    (ha : ∀ x, MvPolynomial.eval x p ≠ 0 → AnalyticAt ℂ f x) {C : ℝ} {N : ℕ}
    (hb : ∀ x, MvPolynomial.eval x p ≠ 0 → ‖f x‖ ≤ C * (1 + ‖x‖) ^ N) :
    ∃ q : Pol d, ∀ x, MvPolynomial.eval x p ≠ 0 → f x = MvPolynomial.eval x q := by
  by_cases hex : ∃ a, MvPolynomial.eval a p ≠ 0
  swap
  · exact ⟨0, fun x hx => (hex ⟨x, hx⟩).elim⟩
  obtain ⟨a, ha₀⟩ := hex
  obtain ⟨P, hP⟩ := ha a ha₀
  let L := fun (v : Vec d) (z : ℂ) => a + z • v
  have hL (v z) : AnalyticAt ℂ (L v) z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hL₀ (v) : L v 0 = a := by simp [L]
  have heval (q : Pol d) (v) : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (L v z) q) univ :=
    fun z _ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hL v z)) q
  have hline (v) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z, MvPolynomial.eval (L v z) p ≠ 0 → g z = f (L v z)) ∧
      ∀ z, ‖g z‖ ≤ C * (1 + ‖L v z‖) ^ N := by
    apply extends_on_line (heval p v) (by rwa [hL₀]) (fun z hz => (ha _ hz).comp (hL v z))
    · exact continuous_const.mul ((continuous_const.add
        (continuous_iff_continuousAt.mpr (fun z => (hL v z).continuousAt)).norm).pow N)
    · exact fun z hz => hb _ hz
  choose g hg he hbound using hline
  have heg (v) : (fun z => f (L v z)) =ᶠ[𝓝 0] g v := by
    have hp₀ : MvPolynomial.eval (L v 0) p ≠ 0 := by rwa [hL₀]
    exact ((heval p v 0 (mem_univ _)).continuousAt.eventually_ne hp₀).mono fun z hz => (he v z hz).symm
  have hhigh (v : Vec d) (m : ℕ) (hm : N < m) : P m (fun _ => v) = 0 := by
    have h' (z : ℂ) (hz : 1 ≤ ‖z‖) :
        ‖g v z‖ ≤ (|C| * (1 + ‖a‖ + ‖v‖) ^ N) * ‖z‖ ^ N := by
      have ht : 1 + ‖L v z‖ ≤ (1 + ‖a‖ + ‖v‖) * ‖z‖ := by
        have ht := norm_add_le a (z • v)
        rw [norm_smul] at ht
        have hh := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
        dsimp only [L]
        linarith
      rw [mul_assoc, ← mul_pow]
      exact (hbound v z).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) ht N)
        (by positivity) (abs_nonneg _))
    have hzero := (line_factorial hP (heg v) m).trans (iteratedDeriv_eq_zero_of_growth (hg v) hm h')
    exact (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  choose Q hQ using fun m => exists_polynomial_diag m (P m) a
  let q := ∑ m ∈ Finset.range (N + 1), Q m
  have hnear : f =ᶠ[𝓝 a] (fun x => MvPolynomial.eval x q) := by
    filter_upwards [hP.eventually_hasSum_sub] with x hx
    have hz (m) (hm : m ∉ Finset.range (N + 1)) : P m (fun _ => x - a) = 0 :=
      hhigh _ m (by simpa using hm)
    simp only [q, map_sum, ← hQ]
    exact hx.unique (hasSum_sum_of_ne_finset_zero hz)
  refine ⟨q, fun x hx => ?_⟩
  let v := x - a
  have h₁ : L v 1 = x := by simp [L, v]
  have ht : Tendsto (L v) (𝓝 0) (𝓝 a) := by simpa only [hL₀] using (hL v 0).continuousAt.tendsto
  have han : AnalyticOnNhd ℂ (g v) univ := fun z _ => (hg v).analyticAt z
  have heq := han.eqOn_of_preconnected_of_eventuallyEq (heval q v) isPreconnected_univ (mem_univ 0)
    ((heg v).symm.trans (ht.eventually hnear)) (mem_univ 1)
  rw [he v 1 (by rwa [h₁]), h₁] at heq
  exact heq

end ZilberPink.PrimeChart
