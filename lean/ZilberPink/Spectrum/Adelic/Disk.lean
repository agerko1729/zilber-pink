import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.RootsOfUnity.Complex
import ZilberPink.Spectrum.Adelic.Completion
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Maximum principle at the center of a disk

Following §A9 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, sample the nth tensor power at dn+1 roots of unity.
Here d bounds the degrees of the entries. The sum of the samples
recovers the value at the center multiplied by dn+1. The triangle
inequality loses at most a linear factor, which disappears on
taking arbitrarily high powers.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι : Type}

def Raw.polynomial (A : Raw ι ℂ) (p : A.Index → Polynomial ℂ) (z : ℂ) : Raw ι ℂ :=
  A.replace (fun i => (p i).eval z)

private theorem roots_sum {m : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ m)
    (p : Polynomial ℂ) (hd : p.natDegree < m) :
    ∑ j ∈ Finset.range m, p.eval (ζ^j) = (m:ℂ)*p.eval 0 := by
  simp_rw [Polynomial.eval_eq_sum_range' hd]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hz : k = 0
  · simp [hz]
  have he := h.pow_ne_one_of_pos_of_lt hz (Finset.mem_range.mp hk)
  have hc : (ζ^k)^m = 1 := by rw [pow_right_comm,h.pow_eq_one,one_pow]
  rw [← Finset.mul_sum]
  simp_rw [show ∀ j : ℕ, (ζ^j)^k = (ζ^k)^j from fun j => pow_right_comm ζ j k]
  rw [geom_sum_eq he,hc,sub_self,zero_div,zero_pow hz,mul_zero,mul_zero]

private theorem sample_power (A : Raw ι ℂ) (p : A.Index → Polynomial ℂ)
    (d : ℕ) (hd : ∀ i, (p i).natDegree ≤ d) (n : ℕ)
    {ζ : ℂ} (h : IsPrimitiveRoot ζ (n*d+1)) :
    (∑ j ∈ Finset.range (n*d+1), fun i : (A.power n).Index => ((A.polynomial p (ζ^j)).power n).val i) =
      fun i => ((n*d+1:ℕ):ℂ) * ((A.polynomial p 0).power n).val i := by
  funext i
  let t (k : Fin n) := p (fun j => i j k)
  have ht : (∏ k, t k).natDegree < n*d+1 := by
    apply Nat.lt_succ_of_le
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, d := Finset.sum_le_sum fun k _ => hd _
      _ = n*d := by simp
  rw [Finset.sum_apply]
  change (∑ j ∈ Finset.range (n*d+1), ∏ k, (t k).eval (ζ^j)) = _ * ∏ k, (t k).eval 0
  simpa only [Polynomial.eval_prod] using roots_sum h _ ht

private theorem remove_factor {x b d : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, x^n ≤ (n*d+1)*b^n) : x ≤ b := by
  by_contra! hbx
  have hx := hb.trans_lt hbx
  have hl := div_nonneg hb hx.le
  have hu := (div_lt_one hx).mpr hbx
  have ht := ((tendsto_self_mul_const_pow_of_lt_one hl hu).const_mul d).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl hu)
  have he (n : ℕ) : 1 ≤ d*((n:ℝ)*(b/x)^n)+(b/x)^n := by
    rw [show d*((n:ℝ)*(b/x)^n)+(b/x)^n=(n*d+1)*(b/x)^n by ring,
      div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hx _),one_mul]
    exact h n
  have := ge_of_tendsto' ht he
  norm_num at this

theorem Local.Price.polynomial_max [Fintype ι] [DecidableEq ι] {q : ℝ}
    (P : Local.Price (LocalNorm.archimedean (ι:=ι) (RingHom.id ℂ)) q) (hq : 0 ≤ q)
    (A : Raw ι ℂ) (p : A.Index → Polynomial ℂ) {b : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → P.val (A.polynomial p z) ≤ b) :
    P.val (A.polynomial p 0) ≤ b := by
  have hpow (T : Raw ι ℂ) (n : ℕ) : P.val (T.power n) = P.val T ^ n := by
    induction n with
    | zero => rw [P.relabel (Raw.Relabel.power_zero T),P.one,pow_zero]
    | succ n ih => rw [P.relabel (Raw.Relabel.power_succ T n),P.times,ih,pow_succ]
  have hsum (T : Raw ι ℂ) (u : ℕ → T.Index → ℂ) (k : ℕ) :
      P.val {T with val := ∑ j ∈ Finset.range (k+1), u j} ≤
        ∑ j ∈ Finset.range (k+1), P.val {T with val := u j} := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ _ (k+1)]
      exact (P.add T _ _).trans (add_le_add_left ih _)
  let d := Finset.univ.sup fun i => (p i).natDegree
  have hd (i) : (p i).natDegree ≤ d := Finset.le_sup (f:=fun k => (p k).natDegree) (Finset.mem_univ i)
  refine remove_factor (d:=(d:ℝ)) ((P.nonneg _).trans (h 1 norm_one)) fun n => ?_
  let m := n*d+1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  let T (z : ℂ) := (A.polynomial p z).power n
  let u (j : ℕ) : (T 0).Index → ℂ := (T (ζ^j)).val
  have he : (∑ j ∈ Finset.range (n*d+1), u j) = fun i => (m:ℂ)*(T 0).val i :=
    sample_power A p d hd n hζ
  have hl := hsum (T 0) u (n*d)
  rw [he,P.scale] at hl
  have hs : 1 ≤ ‖(m:ℂ)‖ ^ q := Real.one_le_rpow (by simpa using hm) hq
  rw [← hpow]
  refine (le_mul_of_one_le_left (P.nonneg (T 0)) hs).trans (hl.trans ?_)
  calc
    _ ≤ ∑ _ ∈ Finset.range m, b^n := Finset.sum_le_sum fun j _ => by
      change P.val ((A.polynomial p (ζ^j)).power n) ≤ b^n
      rw [hpow]
      exact pow_le_pow_left₀ (P.nonneg _) (h _ (by rw [norm_pow,hζ.norm'_eq_one (by omega),one_pow])) n
    _ = _ := by simp [m]

namespace Adelic.Evaluation
open NumberField
open private completed positive_width from ZilberPink.Spectrum.Adelic.Completion

theorem polynomial_max {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : InfinitePlace K)
    (A : Raw C.leg ℂ) (p : A.Index → Polynomial ℂ) {b : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → U.complexPrice ht hw C v (A.polynomial p z) ≤ b) :
    U.complexPrice ht hw C v (A.polynomial p 0) ≤ b := by
  let P := completed U ht hw C v
  have he := positive_width ht hw C
  have hb := (U.complex_nonneg ht hw C v _).trans (h 1 norm_one)
  have hg (z : ℂ) : U.complexPrice ht hw C v (A.polynomial p z) ≤ b ↔
      P.val (A.polynomial p z) ≤ b ^ (sumWidth W τ C)⁻¹ := by
    rw [← Real.rpow_le_rpow_iff (P.nonneg _) (Real.rpow_nonneg hb _) he,Real.rpow_inv_rpow hb he.ne']
    rfl
  exact (hg 0).mpr (P.polynomial_max (div_pos ht he).le A p fun z hz => (hg z).mp (h z hz))

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Maximum principle for a holomorphic tensor

Following §A9 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, pass from polynomials to holomorphic entries. It
suffices to have continuity on the closed disk and holomorphicity
on its interior. First dilate into the interior, then approximate
uniformly by finite Taylor sums.

A fractional linear map moves the center to any prescribed interior
point. Rescaling the entries by a holomorphic exponential also
allows majorants given by real parts, in logarithmic units.
-/

namespace ZilberPink.Spectrum
open Filter Metric
open scoped Topology
noncomputable section

private theorem approx_shrunk {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 → dist (f (r*z)) (p.eval z) < ε := by
  let c (n : ℕ) := (n.factorial:ℂ)⁻¹ * (r:ℂ)^n * iteratedDeriv n f 0
  have hs (z : ℂ) (hz : ‖z‖ ≤ 1) : HasSum (fun n => c n * z^n) (f (r*z)) := by
    have h : (r:ℂ)*z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le hz).trans_lt hr'
    simpa only [c,smul_eq_mul,sub_zero,mul_pow,mul_assoc,mul_left_comm,mul_comm]
      using Complex.hasSum_taylorSeries_on_ball hf h
  have hc : Summable c := by simpa using (hs 1 norm_one.le).summable
  have hu : TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, c n * z^n)
      (fun z => ∑' n, c n * z^n) atTop {z : ℂ | ‖z‖ ≤ 1} :=
    tendstoUniformlyOn_tsum_nat hc.norm fun n z hz => by
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  obtain ⟨N,hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (c n) * Polynomial.X^n,fun z hz => ?_⟩
  simpa only [(hs z hz).tsum_eq,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] using hN z hz

private theorem inner_disk {Y : Type*} [PseudoMetricSpace Y] {f : ℂ → Y}
    (hc : ContinuousOn f (closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Set.MapsTo (fun z : ℂ => r*z) (closedBall 0 1) (ball 0 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → dist (f z) (f (r*z)) < ε := by
  have hu := (isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hc
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt zero_lt_one (sub_lt_self 1 hδ))
  obtain ⟨hr,hd⟩ := max_lt_iff.mp hr
  have hm (z : ℂ) (hz : ‖z‖ ≤ 1) : (r:ℂ)*z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hz).trans_lt hr'
  refine ⟨r,hr,hr',fun z hz => hm z (mem_closedBall_zero_iff.mp hz),fun z hz => ?_⟩
  have hk : dist z ((r:ℂ)*z) < δ := by
    rw [dist_eq_norm,show z - (r:ℂ)*z = ((1-r:ℝ):ℂ)*z by push_cast; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hr')]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hr'.le) hz).trans_lt (by linarith)
  exact h z (mem_closedBall_zero_iff.mpr hz) _ (ball_subset_closedBall (hm z hz)) hk

private theorem approx_disk {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 → dist (f z) (p.eval z) < ε := by
  obtain ⟨r,hr,hr',_,hv⟩ := inner_disk hc (half_pos hε)
  obtain ⟨p,hp⟩ := approx_shrunk hf hr hr' (half_pos hε)
  refine ⟨p,fun z hz => ?_⟩
  linarith [hv z hz,hp z hz,dist_triangle (f z) (f (r*z)) (p.eval z)]

variable {I : Type*} [Fintype I]

/-- Continuous functions of the entries that satisfy the polynomial
maximum principle satisfy it for entries in the disk algebra. -/
theorem disk_center_of_polynomial (Q : (I → ℂ) → ℝ) (hQ : Continuous Q)
    (hp : ∀ (p : I → Polynomial ℂ) (b : ℝ),
      (∀ z : ℂ, ‖z‖ = 1 → Q (fun i => (p i).eval z) ≤ b) → Q (fun i => (p i).eval 0) ≤ b)
    (f : I → ℂ → ℂ) (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (hc : ∀ i, ContinuousOn (f i) (closedBall 0 1)) {b : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → Q (fun i => f i z) ≤ b) :
    Q (fun i => f i 0) ≤ b := by
  let F (z : ℂ) := fun i => f i z
  have hF : IsCompact (F '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (continuousOn_pi.mpr hc)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hu := hF.uniformContinuousAt_of_continuousAt Q (fun _ _ => hQ.continuousAt)
    (r := {x : ℝ × ℝ | dist x.1 x.2 < ε/2}) (Metric.mem_uniformity_dist.mpr ⟨_,half_pos hε,fun _ _ h => h⟩)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_uniformity_dist.mp hu
  choose p hv using fun i => approx_disk (hf i) (hc i) hδ
  have he (z : ℂ) (hz : ‖z‖ ≤ 1) :
      |Q (fun i => f i z) - Q (fun i => (p i).eval z)| < ε/2 := by
    rw [← Real.dist_eq]
    exact hd ((dist_pi_lt_iff hδ).mpr fun i => hv i z hz) ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩
  have hr := hp p (b+ε/2) fun z hz => by
    linarith [(abs_lt.mp (he z hz.le)).1,h z hz]
  linarith [(abs_lt.mp (he 0 (by simp))).2]

/-- A fractional linear map taking the origin to a chosen interior point. -/
private theorem disk_shift (w : ℂ) (hw : ‖w‖ < 1) :
    ∃ φ : ℂ → ℂ, φ 0 = w ∧ DifferentiableOn ℂ φ (closedBall 0 1) ∧
      Set.MapsTo φ (ball 0 1) (ball 0 1) ∧ Set.MapsTo φ (closedBall 0 1) (closedBall 0 1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖φ z‖ = 1 := by
  let g (z : ℂ) := 1 + star w * z
  let φ (z : ℂ) := (w+z) / g z
  have hd (z : ℂ) (hz : ‖z‖ ≤ 1) : g z ≠ 0 := by
    intro h
    have hm : ‖star w * z‖ < 1 := by
      rw [norm_mul,norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg w) hz).trans_lt hw
    rw [show star w * z = -1 from eq_neg_of_add_eq_zero_right h,norm_neg,norm_one] at hm
    exact lt_irrefl _ hm
  have he (z : ℂ) : ‖g z‖^2 - ‖w+z‖^2 = (1-‖w‖^2)*(1-‖z‖^2) := by
    simp [g,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hi (z : ℂ) (hz : ‖z‖ < 1) : ‖φ z‖ < 1 := by
    have h : 0 < (1-‖w‖^2)*(1-‖z‖^2) := mul_pos
      (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg z])
    rw [← he,sub_pos] at h
    unfold φ
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (hd z hz.le))]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hb (z : ℂ) (hz : ‖z‖ = 1) : ‖φ z‖ = 1 := by
    have h := he z
    rw [hz,one_pow,sub_self,mul_zero,sub_eq_zero] at h
    unfold φ
    rw [norm_div,← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h,
      div_self (norm_ne_zero_iff.mpr (hd z hz.le))]
  refine ⟨φ,by simp [φ,g],?_,?_,?_,hb⟩
  · exact (differentiableOn_const w |>.add differentiableOn_id).div
      ((differentiableOn_const 1).add ((differentiableOn_const (star w)).mul differentiableOn_id))
      (fun z hz => hd z (mem_closedBall_zero_iff.mp hz))
  · exact fun z hz => mem_ball_zero_iff.mpr (hi z (mem_ball_zero_iff.mp hz))
  intro z hz
  refine mem_closedBall_zero_iff.mpr ?_
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with h|h
  · exact (hi z h).le
  · exact (hb z h).le

theorem disk_max_of_polynomial (Q : (I → ℂ) → ℝ) (hQ : Continuous Q)
    (hp : ∀ (p : I → Polynomial ℂ) (b : ℝ),
      (∀ z : ℂ, ‖z‖ = 1 → Q (fun i => (p i).eval z) ≤ b) → Q (fun i => (p i).eval 0) ≤ b)
    (f : I → ℂ → ℂ) (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (hc : ∀ i, ContinuousOn (f i) (closedBall 0 1)) {b : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → Q (fun i => f i z) ≤ b) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Q (fun i => f i w) ≤ b := by
  rcases hw.lt_or_eq with ht|ht
  · obtain ⟨φ,h₀,hd,hi,hm,hs⟩ := disk_shift w ht
    rw [← h₀]
    exact disk_center_of_polynomial Q hQ hp (fun i => f i ∘ φ)
      (fun i => (hf i).comp (hd.mono ball_subset_closedBall) hi)
      (fun i => (hc i).comp hd.continuousOn hm) (fun z hz => h _ (hs z hz))
  exact h w ht

theorem Local.Price.holomorphic_max {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℝ}
    (P : Local.Price (LocalNorm.archimedean (ι:=ι) (RingHom.id ℂ)) q) (hq : 0 < q)
    (A : Raw ι ℂ) (f : A.Index → ℂ → ℂ) (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (hc : ∀ i, ContinuousOn (f i) (closedBall 0 1)) {b : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → P.val (A.replace (fun i => f i z)) ≤ b) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    P.val (A.replace (fun i => f i w)) ≤ b :=
  disk_max_of_polynomial _ (P.continuous_val hq A) (fun p _ => P.polynomial_max hq.le A p) f hf hc h hw

namespace Adelic.Evaluation
open NumberField
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : InfinitePlace K)
    (A : Raw C.leg ℂ) (f : A.Index → ℂ → ℂ)

theorem holomorphic_max (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (hc : ∀ i, ContinuousOn (f i) (closedBall 0 1)) {b : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → U.complexPrice ht hw C v (A.replace (fun i => f i z)) ≤ b)
    {w : ℂ} (h₁ : ‖w‖ ≤ 1) : U.complexPrice ht hw C v (A.replace (fun i => f i w)) ≤ b :=
  disk_max_of_polynomial _ (U.complex_continuous ht hw C v A)
    (fun p _ => U.polynomial_max ht hw C v A p) f hf hc h h₁

theorem analytic_max (hf : ∀ i, AnalyticOnNhd ℂ (f i) (closedBall 0 1)) {b : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → U.complexPrice ht hw C v (A.replace (fun i => f i z)) ≤ b)
    {w : ℂ} (h₁ : ‖w‖ ≤ 1) : U.complexPrice ht hw C v (A.replace (fun i => f i w)) ≤ b :=
  U.holomorphic_max ht hw C v A f (fun i => (hf i).differentiableOn.mono ball_subset_closedBall)
    (fun i => (hf i).continuousOn) h h₁

/-- Comparison against the real part of a holomorphic function,
expressed in exponential units so that zeros are allowed. -/
theorem holomorphic_majorant (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (hc : ∀ i, ContinuousOn (f i) (closedBall 0 1)) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hg' : ContinuousOn g (closedBall 0 1))
    (h : ∀ z : ℂ, ‖z‖ = 1 →
      U.complexPrice ht hw C v (A.replace (fun i => f i z)) ≤ Real.exp (g z).re)
    {w : ℂ} (h₁ : ‖w‖ ≤ 1) :
    U.complexPrice ht hw C v (A.replace (fun i => f i w)) ≤ Real.exp (g w).re := by
  let s (z : ℂ) := Complex.exp (-g z / τ)
  let t (i : A.Index) (z : ℂ) := s z * f i z
  have he (z : ℂ) : ‖s z‖ ^ τ = (Real.exp (g z).re)⁻¹ := by
    unfold s
    rw [Complex.norm_exp,Complex.div_ofReal_re,Complex.neg_re,← Real.exp_mul,
      div_mul_cancel₀ _ ht.ne',Real.exp_neg]
  have hm (z : ℂ) : U.complexPrice ht hw C v (A.replace (fun i => t i z)) ≤ 1 ↔
      U.complexPrice ht hw C v (A.replace (fun i => f i z)) ≤ Real.exp (g z).re := by
    have hs := U.complex_scale ht hw C v (A.replace (fun i => f i z)) (s z)
    change U.complexPrice ht hw C v (A.replace (fun i => t i z)) = _ at hs
    rw [hs,he,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  exact (hm w).mp (U.holomorphic_max ht hw C v A t
    (fun i => (hg.neg.div_const _).cexp.mul (hf i))
    (fun i => (hg'.neg.div_const _).cexp.mul (hc i))
    (fun z hz => (hm z).mpr (h z hz)) h₁)

end Adelic.Evaluation

end
end ZilberPink.Spectrum

/-!
## Harmonic comparison on analytic disks

Work with the exponential of the price. Comparison includes
zeros, where the log price is minus infinity. A harmonic
majorant on the open disk is the real part of a holomorphic
function there. Dilate slightly before applying the maximum
principle, since the harmonic conjugate need not extend to
the boundary. This proves the disk criterion of §A9 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Metric NumberField InnerProductSpace
noncomputable section

private theorem approximate_harmonic {h : ℂ → ℝ}
    (hh : HarmonicOnNhd h (ball 0 1)) (hc : ContinuousOn h (closedBall 0 1))
    {ε : ℝ} (he : 0 < ε) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ ContinuousOn G (closedBall 0 1) ∧
      ∀ z, ‖z‖ ≤ 1 → h z ≤ (G z).re ∧ (G z).re ≤ h z + ε := by
  obtain ⟨g,hg,hr⟩ := hh.exists_analyticOnNhd_ball_re_eq
  obtain ⟨r,_,_,hi,hnear⟩ := inner_disk hc (half_pos he)
  let φ := fun z : ℂ => (r:ℂ)*z
  have hp : Differentiable ℂ φ := by unfold φ; fun_prop
  have hf := hg.differentiableOn.comp hp.differentiableOn hi
  let G := fun z : ℂ => g (φ z) + (↑(ε/2) : ℂ)
  have hd : DifferentiableOn ℂ G (closedBall 0 1) := hf.add_const _
  refine ⟨G,hd.mono ball_subset_closedBall,hd.continuousOn,fun z hz => ?_⟩
  have hm : φ z ∈ ball 0 1 := hi (by simpa using hz)
  have hu : (G z).re = h (φ z) + ε/2 := by
    rw [show (G z).re = (g (φ z)).re + ε/2 from rfl]
    exact congrArg (· + ε/2) (hr hm)
  have ha : |h z - h (φ z)| < ε/2 := hnear z hz
  obtain ⟨hl,hh'⟩ := abs_lt.mp ha
  rw [hu]
  constructor <;> linarith

namespace Adelic.Evaluation
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : InfinitePlace K)
    (A : Raw C.leg ℂ) (f : A.Index → ℂ → ℂ)

/-- Harmonic comparison for the log price on the entire disk,
including coefficient arrays that vanish. -/
theorem harmonic_comparison (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (hc : ∀ i, ContinuousOn (f i) (closedBall 0 1)) (h : ℂ → ℝ)
    (hh : HarmonicOnNhd h (ball 0 1)) (hc' : ContinuousOn h (closedBall 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      U.complexPrice ht hw C v (A.replace (fun i => f i z)) ≤ Real.exp (h z))
    {w : ℂ} (hm : ‖w‖ ≤ 1) :
    U.complexPrice ht hw C v (A.replace (fun i => f i w)) ≤ Real.exp (h w) := by
  by_cases hp : 0 < U.complexPrice ht hw C v (A.replace (fun i => f i w))
  · apply (Real.log_le_iff_le_exp hp).mp
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨G,hG,hG',ha⟩ := approximate_harmonic hh hc' he
    have heq := U.holomorphic_majorant ht hw C v A f hf hc G hG hG'
      (fun z hz => (hb z hz).trans (Real.exp_le_exp.mpr (ha z hz.le).1)) hm
    exact ((Real.log_le_iff_le_exp hp).mpr heq).trans (ha w hm).2
  exact (le_of_not_gt hp).trans (Real.exp_pos _).le

/-- The extended logarithm takes the value minus infinity at zero. -/
def complexLogPrice (T : Raw C.leg ℂ) : EReal :=
  ENNReal.log (ENNReal.ofReal (U.complexPrice ht hw C v T))

theorem complexLogPrice_continuous :
    Continuous (fun x : A.Index → ℂ => U.complexLogPrice ht hw C v (A.replace x)) :=
  ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp (U.complex_continuous ht hw C v A))

theorem complexLogPrice_eq_bot : U.complexLogPrice ht hw C v A = ⊥ ↔ A.val = 0 := by
  rw [complexLogPrice,ENNReal.log_eq_bot_iff,ENNReal.ofReal_eq_zero,← U.complex_zero ht hw C v A]
  exact ⟨fun h => le_antisymm h (U.complex_nonneg ht hw C v A),fun h => h.le⟩

private theorem logPrice_le (b : ℝ) :
    U.complexLogPrice ht hw C v A ≤ (b:EReal) ↔ U.complexPrice ht hw C v A ≤ Real.exp b := by
  have hb : (b:EReal) = ENNReal.log (ENNReal.ofReal (Real.exp b)) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _),Real.log_exp]
  rw [complexLogPrice,hb,ENNReal.log_le_log_iff,ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]

/-- Harmonic comparison along every holomorphic disk of
coefficient arrays in a fixed format. -/
theorem logPrice_harmonic (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (hc : ∀ i, ContinuousOn (f i) (closedBall 0 1)) (h : ℂ → ℝ)
    (hh : HarmonicOnNhd h (ball 0 1)) (hc' : ContinuousOn h (closedBall 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      U.complexLogPrice ht hw C v (A.replace (fun i => f i z)) ≤ (h z : EReal))
    {w : ℂ} (hm : ‖w‖ ≤ 1) :
    U.complexLogPrice ht hw C v (A.replace (fun i => f i w)) ≤ (h w : EReal) :=
  (U.logPrice_le ht hw C v _ _).mpr <| U.harmonic_comparison ht hw C v A f hf hc h hh hc'
    (fun z hz => (U.logPrice_le ht hw C v _ _).mp (hb z hz)) hm

end Adelic.Evaluation
end
end ZilberPink.Spectrum
