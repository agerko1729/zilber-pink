import ZilberPink.QuadraticSum.Hyperbola
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Real partial summation

The sum `W c s x` runs over the positive integers through the
floor of $x$. For bounded partial sums of $c$, summation by
parts gives a continuous limit on $s>0$ and a uniform tail
estimate. For the constant sequence, subtract the primitive
of the weight. This gives a nonpositive constant abelTerm on
the open interval $0<s<1$ with error at most $x^{-s}$.
-/

namespace ZilberPink.QuadraticSum

open Filter Set
open scoped Topology
noncomputable section

private def w (s : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)^(-s)

private theorem w_pos (s : ℝ) (n : ℕ) : 0 < w s n := by unfold w;positivity

private theorem w_anti {s : ℝ} (hs : 0 < s) : Antitone (w s) := by
  intro m n h
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) 1) (neg_nonpos.mpr hs.le)

private theorem w_zero {s : ℝ} (hs : 0 < s) : Tendsto (w s) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa only [w,Function.comp_def,Nat.cast_add,Nat.cast_one] using (tendsto_rpow_neg_atTop hs).comp he

private theorem telescope {s : ℝ} (hs : 0 < s) (N : ℕ) :
    HasSum (fun i : ℕ => w s (i+N)-w s (i+N+1)) (w s N) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.mpr (w_anti hs (by omega))) _).mpr
  have he (k : ℕ) : (∑ i ∈ Finset.range k, (w s (i+N)-w s (i+N+1))) = w s N-w s (k+N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,show k+1+N=k+N+1 by omega]
      ring
  simp_rw [he]
  simpa only [Function.comp_def,sub_zero] using
    ((w_zero hs).comp (tendsto_add_atTop_nat N)).const_sub (w s N)

private theorem tail {s C : ℝ} (hs : 0 < s) (f : ℕ → ℝ)
    (h : ∀ i, |f i| ≤ C*(w s i-w s (i+1))) :
    Summable f ∧ ∀ N : ℕ, |∑' i, f (i+N)| ≤ C*w s N := by
  have hh (N : ℕ) : Summable (fun i => f (i+N)) ∧ |∑' i, f (i+N)| ≤ C*w s N := by
    have ht := (telescope hs N).mul_left C
    have hb (i : ℕ) : ‖f (i+N)‖ ≤ C*(w s (i+N)-w s (i+N+1)) := h (i+N)
    have hn := ht.summable.of_norm_bounded hb
    exact ⟨hn,hn.hasSum.norm_le_of_bounded ht hb⟩
  exact ⟨(hh 0).1,fun N => (hh N).2⟩

private def A (c : ℕ → ℝ) (N : ℕ) := ∑ i ∈ Finset.Icc 1 N, c i

private def abelTerm (c : ℕ → ℝ) (s : ℝ) (i : ℕ) := A c (i+1) * (w s i-w s (i+1))

/-- The real Dirichlet series in its absolutely convergent
summation-by-parts form for bounded partial sums and positive exponents. -/
def L (c : ℕ → ℝ) (s : ℝ) := ∑' i, abelTerm c s i

private theorem term_bound {c : ℕ → ℝ} {q s : ℝ} (h : Bounded c q) (hs : 0 < s) (i : ℕ) :
    |abelTerm c s i| ≤ q*(w s i-w s (i+1)) := by
  have hp := sub_nonneg.mpr (w_anti hs (Nat.le_add_right i 1))
  rw [abelTerm,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (h (i+1)) hp

private theorem by_parts (c : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, c i*(i:ℝ)^(-s)) =
      (∑ i ∈ Finset.range N, abelTerm c s i) + A c N * w s N := by
  induction N with
  | zero => simp [A]
  | succ N ih =>
    have h : A c (N+1) = A c N + c (N+1) := Finset.sum_Icc_succ_top (by omega) c
    rw [Finset.sum_Icc_succ_top (by omega),ih,Finset.sum_range_succ,abelTerm,h,Nat.cast_add_one]
    unfold w
    ring

theorem error_L {c : ℕ → ℝ} {q s x : ℝ} (h : Bounded c q) (hs : 0 < s) (hx : 1 ≤ x) :
    |W c s x - L c s| ≤ 2*q*x^(-s) := by
  obtain ⟨ht,hb⟩ := tail hs _ (term_bound h hs)
  let N := ⌊x⌋₊
  have hp := w_pos s N
  have hq : 0 ≤ q := (abs_nonneg _).trans (h 0)
  have he : W c s x - L c s = A c N*w s N - ∑' i, abelTerm c s (i+N) := by
    unfold W L
    rw [by_parts,←ht.sum_add_tsum_nat_add N]
    ring
  have hw : w s N ≤ x^(-s) := Real.rpow_le_rpow_of_nonpos (by positivity)
    (Nat.lt_floor_add_one x).le (neg_nonpos.mpr hs.le)
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos hp]
  have ha : |A c N| * w s N ≤ q*w s N := mul_le_mul_of_nonneg_right (h N) hp.le
  linarith only [ha,hb N,mul_le_mul_of_nonneg_left hw hq]

private theorem continuous_W (c : ℕ → ℝ) (x : ℝ) : Continuous (fun s => W c s x) := by
  unfold W
  apply continuous_finsetSum
  intro i hi
  have hi' : (i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
  exact continuous_const.mul ((Real.continuous_const_rpow hi').comp continuous_neg)

/-- Convergence is uniform for exponents bounded away from zero. -/
theorem continuous_L {c : ℕ → ℝ} {q : ℝ} (h : Bounded c q) : ContinuousOn (L c) (Ioi 0) := by
  intro s hs
  change 0 < s at hs
  have hq : 0 ≤ q := (abs_nonneg _).trans (h 0)
  let a := s/2
  have ha : 0 < a := half_pos hs
  have ha' : a < s := half_lt_self hs
  apply ContinuousAt.continuousWithinAt
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (tendsto_rpow_neg_atTop ha).const_mul (2*q)
  rw [mul_zero] at ht
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually (gt_mem_nhds hε'))).exists
  have hw (t : ℝ) (ht : a ≤ t) : dist (W c t x) (L c t) < ε/3 := by
    rw [Real.dist_eq]
    exact ((error_L h (ha.trans_le ht) hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg ht)) (by positivity))).trans_lt hx'
  have hc := Metric.tendsto_nhds.mp ((continuous_W c x).continuousAt (x:=s)) (ε/3) hε'
  filter_upwards [lt_mem_nhds ha',hc] with t ht he
  have h₁ := dist_triangle (L c t) (W c t x) (L c s)
  have h₂ := dist_triangle (W c t x) (W c s x) (L c s)
  rw [dist_comm (L c t) (W c t x)] at h₁
  linarith only [h₁,h₂,hw t ht.le,hw s ha'.le,he]

/-!
## Removing the main abelTerm for constant coefficients

The primitive of the weight has increments between the two
endpoint values on intervals of length one. The error left
at infinity is therefore the sum of nonnegative defects.
-/

private def g (s x : ℝ) := x^(1-s)/(1-s)

private theorem g_deriv {s x : ℝ} (hs : s < 1) (hx : 0 < x) : HasDerivAt (g s) (x^(-s)) x := by
  have h := (Real.hasDerivAt_rpow_const (p:=1-s) (Or.inl hx.ne')).div_const (1-s)
  rw [show 1-s-1=-s by ring,mul_div_cancel_left₀ _ (sub_pos.mpr hs).ne'] at h
  exact h

private theorem increment {s a b : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) (hab : a ≤ b) :
    b^(-s)*(b-a) ≤ g s b - g s a ∧ g s b - g s a ≤ a^(-s)*(b-a) := by
  rcases hab.eq_or_lt with rfl | hl
  · simp
  obtain ⟨c,⟨hc,hc'⟩,he⟩ := exists_hasDerivAt_eq_slope (g s) (fun x => x^(-s)) hl
    (fun x hx => (g_deriv hs' (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => g_deriv hs' (ha.trans hx.1))
  rw [eq_div_iff (sub_pos.mpr hl).ne'] at he
  rw [←he]
  exact ⟨mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (ha.trans hc) hc'.le
      (neg_nonpos.mpr hs.le)) (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha hc.le
      (neg_nonpos.mpr hs.le)) (sub_nonneg.mpr hab)⟩

private def defect (s : ℝ) (i : ℕ) := g s ((i:ℝ)+2) - g s ((i:ℝ)+1) - w s (i+1)

private theorem defect_bound {s : ℝ} (hs : 0 < s) (hs' : s < 1) (i : ℕ) :
    0 ≤ defect s i ∧ defect s i ≤ w s i - w s (i+1) := by
  have he := increment hs hs' (show 0 < (i:ℝ)+1 by positivity) (show (i:ℝ)+1 ≤ i+2 by linarith)
  rw [show (i:ℝ)+2-((i:ℝ)+1)=1 by ring,mul_one,mul_one] at he
  unfold defect w
  rw [Nat.cast_add_one,show (i:ℝ)+1+1 = i+2 by ring]
  exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

/-- The constant abelTerm in real power summation below exponent one. -/
def Z (s : ℝ) := 1-g s 1-∑' i, defect s i

theorem nonpos_Z {s : ℝ} (hs : 0 < s) (ht : s < 1) : Z s ≤ 0 := by
  have h : 0 ≤ ∑' i, defect s i := tsum_nonneg fun i => (defect_bound hs ht i).1
  have hg : 1 ≤ g s 1 := by
    rw [g,Real.one_rpow,le_div_iff₀ (sub_pos.mpr ht)]
    linarith
  unfold Z
  linarith

private theorem defect_sum (s : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, (i:ℝ)^(-s)) =
      1-g s 1 + g s ((N:ℝ)+1)-w s N-(∑ i ∈ Finset.range N, defect s i) := by
  induction N with
  | zero => simp [w]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih,Finset.sum_range_succ,defect,
      Nat.cast_add_one,show (N:ℝ)+1+1 = N+2 by ring]
    unfold w
    ring

theorem error_Z_sharp {s x : ℝ} (hs : 0 < s) (ht : s < 1) (hx : 1 ≤ x) :
    |W (fun _ => 1) s x - x^(1-s)/(1-s) - Z s| ≤ x^(-s) := by
  have h (i) := defect_bound hs ht i
  obtain ⟨ht',hb⟩ := tail (C:=1) hs (defect s) (fun i => by
    rw [abs_of_nonneg (h i).1,one_mul]
    exact (h i).2)
  let N := ⌊x⌋₊
  have hw := w_pos s N
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hN : x ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one x).le
  have hN' : (N:ℝ)+1-x ≤ 1 := by have hf : (N:ℝ) ≤ x := Nat.floor_le hp.le; linarith
  have hw' : w s N ≤ x^(-s) := Real.rpow_le_rpow_of_nonpos hp hN (neg_nonpos.mpr hs.le)
  have hinc := increment hs ht hp hN
  have h₀ := (mul_nonneg hw.le (sub_nonneg.mpr hN)).trans hinc.1
  have h₁ := hinc.2.trans (mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) hN')
  have h₂ : 0 ≤ ∑' i, defect s (i+N) := tsum_nonneg fun i => (h _).1
  have h₃ := hb N
  rw [abs_of_nonneg h₂,one_mul] at h₃
  have he : W (fun _ => 1) s x - x^(1-s)/(1-s) - Z s =
      g s ((N:ℝ)+1)-g s x-w s N+∑' i, defect s (i+N) := by
    change W _ _ _ - g s x - _ = _
    simp only [W,one_mul,Z]
    rw [defect_sum,← ht'.sum_add_tsum_nat_add N]
    ring
  rw [he]
  exact abs_le.mpr ⟨by linarith only [h₀,h₂,hw'], by linarith only [h₁,h₃]⟩

theorem error_Z {s x : ℝ} (hs : 0 < s) (ht : s < 1) (hx : 1 ≤ x) :
    |W (fun _ => 1) s x - x^(1-s)/(1-s) - Z s| ≤ 4*x^(-s) :=
  (error_Z_sharp hs ht hx).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

end
end ZilberPink.QuadraticSum
