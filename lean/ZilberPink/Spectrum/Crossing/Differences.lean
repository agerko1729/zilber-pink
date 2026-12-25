import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

/-! # Iterated backward differences of integer sequences -/

namespace ZilberPink.Spectrum.Fermion

def diff : ℕ → (ℤ → ℤ) → (ℤ → ℤ)
  | 0, f => f
  | d+1, f => fun s => diff d f s - diff d f (s-1)

@[simp] theorem diff_zero (f : ℤ → ℤ) : diff 0 f = f := rfl

theorem diff_succ (d : ℕ) (f : ℤ → ℤ) (s : ℤ) :
    diff (d+1) f s = diff d f s - diff d f (s-1) := rfl

theorem diff_add_degree (m n : ℕ) (f : ℤ → ℤ) : diff (m+n) f = diff m (diff n f) := by
  induction m with
  | zero => simp
  | succ m ih => funext s; rw [Nat.succ_add, diff_succ, diff_succ, ih]

theorem diff_local {d : ℕ} {f g : ℤ → ℤ} {s : ℤ}
    (h : ∀ u, s-(d:ℤ) ≤ u → u ≤ s → f u = g u) : diff d f s = diff d g s := by
  induction d generalizing s with
  | zero => exact h s (by simp) le_rfl
  | succ d ih =>
    rw [diff_succ, diff_succ]
    exact congrArg₂ (· - ·) (ih fun u hl hu => h u (by omega) hu)
      (ih fun u hl hu => h u (by omega) (by omega))

theorem diff_add (d : ℕ) (f g : ℤ → ℤ) (s : ℤ) :
    diff d (fun u => f u + g u) s = diff d f s + diff d g s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [diff_succ, ih]; ring

theorem diff_sub (d : ℕ) (f g : ℤ → ℤ) (s : ℤ) :
    diff d (fun u => f u - g u) s = diff d f s - diff d g s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [diff_succ, ih]; ring

theorem diff_const_mul (d : ℕ) (a : ℤ) (f : ℤ → ℤ) (s : ℤ) :
    diff d (fun u => a * f u) s = a * diff d f s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [diff_succ, ih, mul_sub]

theorem diff_mul_const (d : ℕ) (f : ℤ → ℤ) (a : ℤ) (s : ℤ) :
    diff d (fun u => f u * a) s = diff d f s * a := by
  simpa only [mul_comm a] using diff_const_mul d a f s

theorem diff_sum {ι : Type*} (d : ℕ) (I : Finset ι) (f : ι → ℤ → ℤ) (s : ℤ) :
    diff d (fun u => ∑ i ∈ I, f i u) s = ∑ i ∈ I, diff d (f i) s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [diff_succ, ih, Finset.sum_sub_distrib]

@[simp] theorem diff_const_zero (d : ℕ) (s : ℤ) : diff d (fun _ => 0) s = 0 := by
  simpa using diff_const_mul d 0 (fun _ => 0) s

theorem diff_eq_zero {d : ℕ} {f : ℤ → ℤ} {s : ℤ}
    (h : ∀ u, s-(d:ℤ) ≤ u → u ≤ s → f u = 0) : diff d f s = 0 :=
  (diff_local h).trans (diff_const_zero d s)

end ZilberPink.Spectrum.Fermion

/-!
## Truncated binomial kernels

Each difference lowers the degree by one up to a boundary term.
One-sided bounds on the support let us discard these terms.
-/

namespace ZilberPink.Spectrum.Fermion

def leftKernel (d N : ℕ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ r ∈ Finset.range N, ((r+d).choose d : ℤ) * f (s-r)

def rightKernel (d N : ℕ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ r ∈ Finset.range N, ((r+d).choose d : ℤ) * f (s+r+d+1)

def delta (s : ℤ) : ℤ := if s = 0 then 1 else 0

private theorem pascal_sum (d N : ℕ) (g : ℕ → ℤ) :
    ∑ r ∈ Finset.range N, ((r+d+1).choose (d+1):ℤ) * (g r - g (r+1)) =
      (∑ r ∈ Finset.range N, ((r+d).choose d:ℤ) * g r) - ((N+d).choose (d+1):ℤ) * g N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, show N+1+d=N+d+1 by omega,
      Nat.choose_succ_succ', Nat.cast_add]
    ring

private theorem left_step (d N : ℕ) (f : ℤ → ℤ) (s : ℤ) :
    diff 1 (leftKernel (d+1) N f) s =
      leftKernel d N f s - ((N+d).choose (d+1):ℤ) * f (s-N) := by
  unfold leftKernel
  rw [diff_succ, diff_zero, ← Finset.sum_sub_distrib, ← pascal_sum d N (fun r => f (s-r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub, ← Nat.add_assoc, show s-1-r = s-↑(r+1) by omega]

private theorem right_step (d N : ℕ) (f : ℤ → ℤ) (s : ℤ) :
    diff 1 (rightKernel (d+1) N f) s =
      -(rightKernel d N f s - ((N+d).choose (d+1):ℤ) * f (s+N+d+1)) := by
  unfold rightKernel
  rw [diff_succ, diff_zero, ← Finset.sum_sub_distrib, ← pascal_sum d N (fun r => f (s+r+d+1)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub, ← Nat.add_assoc, show s-1+r+↑(d+1)+1 = s+r+d+1 by omega,
    show s+r+↑(d+1)+1 = s+↑(r+1)+d+1 by omega]
  ring

private theorem reduce_left (d N : ℕ) (f : ℤ → ℤ) (s : ℤ) (h : ∀ r ≤ s-N, f r = 0) :
    diff d (leftKernel d N f) s = leftKernel 0 N f s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [diff_add_degree, ← ih]
    refine diff_local fun r _ hr => ?_
    rw [left_step, h _ (by omega), mul_zero, sub_zero]

private theorem reduce_right (d N : ℕ) (f : ℤ → ℤ) (s : ℤ) (h : ∀ r, s+N < r → f r = 0) :
    diff d (rightKernel d N f) s = (-1)^d * rightKernel 0 N f s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [diff_add_degree, pow_succ', mul_assoc, ← ih, ← diff_const_mul]
    refine diff_local fun r hr _ => ?_
    rw [right_step, h _ (by omega), mul_zero, sub_zero, neg_one_mul]

private theorem left_zero (N : ℕ) (f : ℤ → ℤ) (s : ℤ) :
    leftKernel 0 N f s - leftKernel 0 N f (s-1) = f s - f (s-N) := by
  induction N with
  | zero => simp [leftKernel]
  | succ N ih =>
    simp only [leftKernel, Nat.choose_zero_right, Nat.cast_one, one_mul, Finset.sum_range_succ] at ih ⊢
    rw [show s-1-N = s-↑(N+1) by omega]
    omega

private theorem right_zero (N : ℕ) (f : ℤ → ℤ) (s : ℤ) :
    rightKernel 0 N f s - rightKernel 0 N f (s-1) = f (s+N) - f s := by
  induction N with
  | zero => simp [rightKernel]
  | succ N ih =>
    simp only [rightKernel, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, one_mul,
      Finset.sum_range_succ] at ih ⊢
    rw [show s-1+N+1 = s+N by omega, show s+N+1 = s+↑(N+1) by omega]
    omega

theorem diff_leftKernel (d N : ℕ) (f : ℤ → ℤ) (s : ℤ) (h : ∀ r ≤ s-N, f r = 0) :
    diff (d+1) (leftKernel d N f) s = f s := by
  rw [diff_succ, reduce_left _ _ _ _ h, reduce_left _ _ _ _ (fun r hr => h r (by omega)),
    left_zero, h _ le_rfl, sub_zero]

theorem diff_rightKernel (d N : ℕ) (f : ℤ → ℤ) (s : ℤ) (h : ∀ r, s+N ≤ r → f r = 0) :
    diff (d+1) (rightKernel d N f) s = (-1)^(d+1) * f s := by
  rw [diff_succ, reduce_right _ _ _ _ (fun r hr => h r hr.le),
    reduce_right _ _ _ _ (fun r hr => h r (by omega)), ← mul_sub, right_zero, h _ le_rfl, pow_succ]
  ring

theorem leftKernel_delta (d N : ℕ) (s : ℤ) (h : s < N) :
    diff d (leftKernel d N delta) s = if 0 ≤ s then 1 else 0 := by
  rw [reduce_left d N delta s (fun r hr => if_neg (by omega))]
  simp only [leftKernel, Nat.choose_zero_right, Nat.cast_one, one_mul, delta]
  by_cases hs : 0 ≤ s
  · rw [if_pos hs, Finset.sum_eq_single_of_mem s.toNat (Finset.mem_range.mpr (by omega))]
    · exact if_pos (by omega)
    · exact fun r _ hr => if_neg (by omega)
  rw [if_neg hs]
  exact Finset.sum_eq_zero fun r _ => if_neg (by omega)

theorem rightKernel_delta (d N : ℕ) (s : ℤ) (h : -(N:ℤ) ≤ s) :
    diff d (rightKernel d N delta) s = if s < 0 then (-1)^d else 0 := by
  rw [reduce_right d N delta s (fun r hr => if_neg (by omega))]
  simp only [rightKernel, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, one_mul, delta]
  by_cases hs : s < 0
  · rw [if_pos hs, Finset.sum_eq_single_of_mem (-s-1).toNat (Finset.mem_range.mpr (by omega))]
    · rw [if_pos (by omega), mul_one]
    · exact fun r _ hr => if_neg (by omega)
  rw [if_neg hs, Finset.sum_eq_zero, mul_zero]
  exact fun r _ => if_neg (by omega)

end ZilberPink.Spectrum.Fermion

/-! ## Contraction coefficients for two orders of differentiation -/

namespace ZilberPink.Spectrum.Fermion

theorem shift_choose (i j M : ℕ) (f : ℕ → ℤ) :
    (∑ r ∈ Finset.range M, ((r+i).choose i:ℤ) * r.choose j * f r) =
      ((i+j).choose i:ℤ) * ∑ r ∈ Finset.range (M-j), ((r+(i+j)).choose (i+j):ℤ) * f (r+j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : M < j
    · rw [Nat.choose_eq_zero_of_lt h, show M+1-j = M-j by omega]
      simp
    rw [show M+1-j = (M-j)+1 by omega, Finset.sum_range_succ, mul_add,
      show M-j+(i+j)=M+i by omega, show M-j+j=M by omega]
    have he := Nat.choose_mul (n := M+i) (k := i+j) (s := i) (by omega)
    rw [Nat.add_sub_cancel_right, Nat.add_sub_cancel_left] at he
    rw [← mul_assoc, ← Nat.cast_mul, ← he, Nat.mul_comm, Nat.cast_mul]

end ZilberPink.Spectrum.Fermion

/-! ## Expanding a difference over a common finite interval -/

namespace ZilberPink.Spectrum.Fermion

theorem diff_shift (d : ℕ) (f : ℤ → ℤ) (t s : ℤ) :
    diff d (fun i => f (i+t)) s = diff d f (s+t) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [diff_succ, diff_succ, ih, ih, show s-1+t=s+t-1 by omega]

def diffCoeff (d k : ℕ) : ℤ := diff d (fun i => if i = -(k:ℤ) then 1 else 0) 0

theorem diffCoeff_of_gt {d k : ℕ} (h : d < k) : diffCoeff d k = 0 :=
  diff_eq_zero (fun _ _ _ => if_neg (by omega))

theorem diff_expand (d N : ℕ) (f : ℤ → ℤ) (s : ℤ) (h : d < N) :
    diff d f s = ∑ k ∈ Finset.range N, diffCoeff d k * f (s-k) := by
  let g (k : ℕ) (i : ℤ) := (if i = -(k:ℤ) then 1 else 0) * f (s-k)
  have he : diff d (fun i => f (i+s)) 0 = diff d (fun i => ∑ k ∈ Finset.range N, g k i) 0 := by
    refine diff_local fun i hl hu => ?_
    simp only [g, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single_of_mem (-i).toNat (Finset.mem_range.mpr (by omega))]
    · rw [if_pos (by omega), show i+s=s-↑(-i).toNat by omega]
    · exact fun k _ hk => if_neg (by omega)
  rw [diff_shift, zero_add, diff_sum] at he
  simpa only [g, diff_mul_const, diffCoeff] using he

end ZilberPink.Spectrum.Fermion
