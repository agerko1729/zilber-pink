import ZilberPink.ABEJetOrder
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Nat.Digits.Defs

/-!
# Recovering a multivariate jet from a single arc

For total degree at most N, the exponent along the arc encodes
the total degree followed by the individual exponents in base N+2.
The analytic remainder vanishes through all orders used for recovery.
-/

namespace ZilberPink.Coordinates.FlagJets

open Filter Finset Asymptotics
open scoped Topology
noncomputable section
variable {d N : ℕ}

def exponent (d N : ℕ) (i : Fin d) : ℕ := (N+2)^d + (N+2)^i.val

def arc (d N : ℕ) (t : ℂ) : Vec d := fun i => t ^ exponent d N i

/-- Last derivative order used along the arc. -/
def length (d N : ℕ) : ℕ := (N+2)^d * (N+1) - 1

@[simp] theorem arc_zero (d N : ℕ) : arc d N 0 = 0 := by
  ext i
  exact zero_pow (by unfold exponent; positivity)

theorem arc_analytic (d N : ℕ) (t : ℂ) : AnalyticAt ℂ (arc d N) t :=
  analyticAt_pi_iff.mpr fun i => analyticAt_id.pow (exponent d N i)

def order (N : ℕ) (a : Fin d →₀ ℕ) : ℕ := ∑ i, exponent d N i * a i

private theorem digits (b : ℕ) (a : Fin d → ℕ) :
    Nat.ofDigits b (List.ofFn a) = ∑ i, b^i.val * a i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]

private theorem order_eq (N : ℕ) (a : Fin d →₀ ℕ) :
    order N a = (N+2)^d * (∑ i, a i) + Nat.ofDigits (N+2) (List.ofFn a) := by
  simp only [order, exponent, add_mul, sum_add_distrib, mul_sum, digits]

private theorem digit_lt {a : Fin d →₀ ℕ} (ha : ∑ i, a i ≤ N) :
    ∀ x ∈ List.ofFn a, x < N+2 := by
  rintro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have h := (single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)).trans ha
  omega

private theorem code_lt {a : Fin d →₀ ℕ} (ha : ∑ i, a i ≤ N) :
    Nat.ofDigits (N+2) (List.ofFn a) < (N+2)^d := by
  simpa only [List.length_ofFn] using Nat.ofDigits_lt_base_pow_length (by omega) (digit_lt ha)

theorem order_le {a : Fin d →₀ ℕ} (ha : ∑ i, a i ≤ N) : order N a ≤ length d N := by
  rw [order_eq, length, mul_add, mul_one]
  have := Nat.mul_le_mul_left ((N+2)^d) ha
  have := code_lt ha
  omega

private theorem order_inj {a b : Fin d →₀ ℕ} (ha : ∑ i, a i ≤ N) (hb : ∑ i, b i ≤ N)
    (he : order N a = order N b) : a = b := by
  have h := congrArg (fun k => k % (N+2)^d) he
  simp only [order_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (code_lt ha), Nat.mod_eq_of_lt (code_lt hb)] at h
  exact DFunLike.coe_injective (List.ofFn_injective (Nat.ofDigits_inj_of_len_eq
    (by omega) (by simp) (digit_lt ha) (digit_lt hb) h))

private theorem vanishes_arc {f : Vec d → ℂ} (hf : AnalyticAt ℂ f 0)
    (hv : f ∈ Jets.vanishingGerms d (N+1)) {k : ℕ} (hk : k ≤ length d N) :
    iteratedDeriv k (f ∘ arc d N) 0 = 0 := by
  let g := fun t : Vec 1 => arc d N (t 0)
  have hz : g 0 = 0 := arc_zero d N
  have hg : AnalyticAt ℂ g 0 :=
    (arc_analytic d N 0).comp_of_eq (analyticAt_pi_iff.mp analyticAt_id 0) rfl
  let M := (N+2)^d
  have hb : ∀ᶠ t in 𝓝 (0 : Vec 1), ‖g t‖ ≤ ‖t‖^M := by
    filter_upwards [Metric.ball_mem_nhds _ zero_lt_one] with t ht
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    change ‖t 0 ^ exponent d N i‖ ≤ _
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm t 0) _).trans
      (pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.mp ht).le (Nat.le_add_right ..))
  have hv' : (f ∘ g) ∈ Jets.vanishingGerms 1 (M*(N+1)) := by
    change f =O[𝓝 0] (fun t => ‖t‖^(N+1)) at hv
    refine (hv.comp_tendsto (hz ▸ hg.continuousAt.tendsto)).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [hb] with t ht
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_norm, one_mul, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ht _
  have hlt : k < M*(N+1) := by
    have : 0 < M*(N+1) := by unfold M; positivity
    change k ≤ M*(N+1) - 1 at hk
    omega
  have he := (Jets.vanishing_iff_lines (hf.comp_of_eq hg hz)).mp hv' k hlt (fun _ => 1)
  simpa only [g, Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_one] using he

private theorem monomial_arc (p : MvPolynomial (Fin d) ℂ) (v : Vec d) (e : Fin d → ℕ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => MvPolynomial.eval (fun i => t^e i * v i) p) 0 =
      (k.factorial : ℂ) * ∑ a ∈ p.support with (∑ i, e i * a i) = k,
        p.coeff a * ∏ i, v i ^ a i := by
  let w := fun a : Fin d →₀ ℕ => ∑ i, e i * a i
  let u := fun a : Fin d →₀ ℕ => p.coeff a * ∏ i, v i ^ a i
  have he (t : ℂ) : MvPolynomial.eval (fun i => t^e i * v i) p =
      ∑ a ∈ p.support, t ^ w a * u a := by
    rw [MvPolynomial.eval_eq']
    refine sum_congr rfl fun a _ => ?_
    simp only [mul_pow, ← pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum, w, u]
    exact mul_left_comm ..
  have ha (a) : AnalyticAt ℂ (fun t : ℂ => t ^ w a * u a) 0 :=
    (analyticAt_id.pow _).mul analyticAt_const
  simp_rw [he]
  rw [iteratedDeriv_fun_sum (fun a _ => (ha a).contDiffAt), mul_sum, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  change _ = if w a = k then (k.factorial : ℂ) * u a else 0
  simp only [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero, Nat.cast_ite, Nat.cast_zero,
    ite_mul, zero_mul, eq_comm (a := k)]
  by_cases h : w a = k <;> simp [h]

variable {F G : Vec d → ℂ} {v : Vec d} {n : ℕ}

/-- An explicit linear combination of arc derivatives, with rational
coefficients when the direction has rational coordinates. -/
theorem line_eq (hF : AnalyticAt ℂ F 0) (v : Vec d) (hn : n ≤ N) :
    iteratedDeriv n (fun t : ℂ => F (t • v)) 0 =
      (n.factorial : ℂ) * ∑ a ∈ (univ : Finset (Fin d)).finsuppAntidiag n,
        iteratedDeriv (order N a) (F ∘ arc d N) 0 / (order N a).factorial * ∏ i, v i ^ a i := by
  obtain ⟨p, hp, hr⟩ := Jets.exists_taylor hF N
  let P := fun t => MvPolynomial.eval t p
  have hP : AnalyticAt ℂ P 0 := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  have hv : (fun t => F t - P t) ∈ Jets.vanishingGerms d (N+1) := hr
  have hb (a) (ha : a ∈ p.support) : ∑ i, a i ≤ N := by
    have h := (MvPolynomial.le_totalDegree ha).trans hp
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hc (a : Fin d →₀ ℕ) (ha : ∑ i, a i ≤ N) :
      iteratedDeriv (order N a) (F ∘ arc d N) 0 / (order N a).factorial = p.coeff a := by
    let k := order N a
    have he := vanishes_arc (hF.fun_sub hP) hv (order_le ha)
    change iteratedDeriv k (fun t => (F ∘ arc d N) t - (P ∘ arc d N) t) 0 = 0 at he
    rw [iteratedDeriv_fun_sub (hF.comp_of_eq (arc_analytic d N 0) (arc_zero d N)).contDiffAt
      (hP.comp_of_eq (arc_analytic d N 0) (arc_zero d N)).contDiffAt, sub_eq_zero] at he
    have hm := monomial_arc p (fun _ => 1) (exponent d N) k
    simp only [mul_one, one_pow, prod_const_one] at hm
    change iteratedDeriv k (P ∘ arc d N) 0 =
      (k.factorial : ℂ) * ∑ b ∈ p.support with order N b = k, p.coeff b at hm
    rw [sum_eq_single a] at hm
    · exact (div_eq_iff (by exact_mod_cast k.factorial_ne_zero)).mpr ((he.trans hm).trans (mul_comm ..))
    · intro b hit hne
      obtain ⟨hs, heq⟩ := mem_filter.mp hit
      exact (hne (order_inj (hb b hs) ha heq)).elim
    · intro h
      exact MvPolynomial.notMem_support_iff.mp fun hs => h (mem_filter.mpr ⟨hs, rfl⟩)
  have hl := (Jets.vanishing_iff_lines (hF.fun_sub hP)).mp hv n (by omega) v
  have hx : AnalyticAt ℂ (fun t : ℂ => t • v) 0 := analyticAt_id.smul analyticAt_const
  have hf : AnalyticAt ℂ (fun t : ℂ => F (t • v)) 0 := hF.comp_of_eq hx (zero_smul _ _)
  have hq : AnalyticAt ℂ (fun t : ℂ => P (t • v)) 0 := hP.comp_of_eq hx (zero_smul _ _)
  change iteratedDeriv n (fun t : ℂ => F (t • v) - P (t • v)) 0 = 0 at hl
  rw [iteratedDeriv_fun_sub hf.contDiffAt hq.contDiffAt, sub_eq_zero] at hl
  have hm := monomial_arc p v (fun _ => 1) n
  simp only [pow_one, one_mul] at hm
  rw [hl.trans hm]
  refine congrArg ((n.factorial : ℂ) * ·) ?_
  let S := (univ : Finset (Fin d)).finsuppAntidiag n
  trans ∑ a ∈ S, p.coeff a * ∏ i, v i ^ a i
  · refine sum_subset (fun a ha => mem_finsuppAntidiag.mpr ⟨(mem_filter.mp ha).2, subset_univ _⟩) ?_
    intro a ha h
    have hn' : a ∉ p.support := fun hs => h (mem_filter.mpr ⟨hs, (mem_finsuppAntidiag.mp ha).1⟩)
    rw [MvPolynomial.notMem_support_iff.mp hn', zero_mul]
  exact sum_congr rfl fun a ha => by rw [hc a ((mem_finsuppAntidiag.mp ha).1.le.trans hn)]

theorem line_mem (hF : AnalyticAt ℂ F 0) (K : Subfield ℂ)
    (ha : ∀ k ≤ length d N, iteratedDeriv k (F ∘ arc d N) 0 ∈ K)
    (hv : ∀ i, v i ∈ K) (hn : n ≤ N) :
    iteratedDeriv n (fun t : ℂ => F (t • v)) 0 ∈ K := by
  rw [line_eq hF v hn]
  refine K.mul_mem (natCast_mem _ _) (K.sum_mem fun a h => ?_)
  have hk := order_le ((mem_finsuppAntidiag.mp h).1.le.trans hn)
  exact K.mul_mem (K.div_mem (ha _ hk) (natCast_mem _ _))
    (K.prod_mem fun i _ => K.pow_mem (hv i) _)

/-- The comparison is algebraic in the jet data. The field homomorphism
need not be continuous. -/
theorem line_map (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (σ : ℂ →+* ℂ)
    (ha : ∀ k ≤ length d N, σ (iteratedDeriv k (F ∘ arc d N) 0) = iteratedDeriv k (G ∘ arc d N) 0)
    (v : Vec d) (hn : n ≤ N) :
    σ (iteratedDeriv n (fun t : ℂ => F (t • v)) 0) =
      iteratedDeriv n (fun t : ℂ => G (t • (σ ∘ v))) 0 := by
  rw [line_eq hF v hn, line_eq hG (σ ∘ v) hn, map_mul, map_natCast, map_sum]
  refine congrArg ((n.factorial : ℂ) * ·) (sum_congr rfl fun a h => ?_)
  have hk := order_le ((mem_finsuppAntidiag.mp h).1.le.trans hn)
  simp only [map_mul, map_div₀, map_natCast, map_prod, map_pow, Function.comp_apply, ha _ hk]

end
end ZilberPink.Coordinates.FlagJets
