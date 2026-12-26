import ZilberPink.Spectrum.Transport
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Masking a tensor by bounded integer sums

The copying and decoding arguments of OpenAI, *Arithmetic tensor
geometry*, use a shared label to test whether a sum of local integers
is zero. Here we interpolate at powers of two. Only the sum on the
support of the tensor needs a bound.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι : Type} {K : Type*} [Field K] [CharZero K]

private theorem indicator_coefficients (B : ℕ) :
    ∃ c : Fin (2*B+1) → K, ∀ a : ℤ, |a| ≤ (B:ℤ) →
      ∑ j, c j * ((2:K)^a)^j.val = if a = 0 then 1 else 0 := by
  let s := Finset.Icc (-(B:ℤ)) (B:ℤ)
  let t (a : ℤ) := (2:K)^a
  have ht : Function.Injective t := by
    intro i j h
    apply zpow_right_injective₀ (by norm_num : (0:ℚ) < 2) (by norm_num)
    apply (Rat.cast_injective (α := K))
    simpa only [Rat.cast_zpow, Rat.cast_ofNat] using h
  have h₀ : (0:ℤ) ∈ s := by simp [s]
  let P := Lagrange.basis s t 0
  have hP : P.natDegree < 2*B+1 := by
    rw [show P.natDegree = s.card - 1 from Lagrange.natDegree_basis ht.injOn h₀]
    unfold s
    rw [Int.card_Icc]
    omega
  refine ⟨fun j => P.coeff j.val, fun a ha => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => P.coeff j * (t a)^j),
    ← Polynomial.eval_eq_sum_range' hP]
  by_cases h : a = 0
  · subst a
    exact Lagrange.eval_basis_self ht.injOn h₀
  rw [if_neg h]
  exact Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_Icc.mpr (abs_le.mp ha))

private theorem powers_sum [DecidableEq ι] (S : Finset ι) (u : ι → ℤ) :
    ∏ i ∈ S, (2:K)^(u i) = (2:K)^(∑ i ∈ S, u i) := by
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ two_ne_zero]

namespace Raw
variable [Fintype ι] [DecidableEq ι] (A : Raw ι K) (S : Finset ι) (u : ∀ i, A.site i → ℤ)

/-- Keep the entries where the sum of the local contributions on S vanishes. -/
def sumMask : Raw ι K :=
  {A with val := fun x => if ∑ i ∈ S, u i (x i) = 0 then A.val x else 0}

/-- Each monomial separates into one factor per selected leg.
One distinguished leg also supplies the polynomial coefficient. -/
theorem sumMask_restr (B : ℕ) (hS : S.Nonempty)
    (hb : ∀ x, A.val x ≠ 0 → |∑ i ∈ S, u i (x i)| ≤ (B:ℤ)) :
    (A.sumMask S u).Restr (A.times (merge (Subtype.val : ↥S → ι) (diagonal (2*B+1)))) := by
  classical
  obtain ⟨c,hc⟩ := indicator_coefficients (K := K) B
  obtain ⟨o,ho⟩ := hS
  let D := merge (Subtype.val : ↥S → ι) (diagonal (2*B+1) : Raw ↥S K)
  let g (i : ι) (z : A.site i) (j : Fin (2*B+1)) :=
    (if i = o then c j else 1) * ((2:K)^u i z)^j.val
  let l (i : ι) (z : A.site i) (b : D.site i) :=
    if h : i ∈ S then g i z (b ⟨⟨i,h⟩,rfl⟩) else 1
  have he (x : A.Index) (j : Fin (2*B+1)) :
      ∏ i, l i (x i) (fun _ => j) = c j * ((2:K)^(∑ i ∈ S, u i (x i)))^j.val := by
    simp only [l, dite_eq_ite, Finset.prod_ite_mem, Finset.univ_inter, g]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos ho, Finset.prod_pow, powers_sum]
  refine ⟨fun i x y => (if y.1 = x then 1 else 0) * l i x y.2, fun x => ?_⟩
  change (if ∑ i ∈ S, u i (x i) = 0 then A.val x else 0) =
    (A.times D).eval (fun i y => (if y.1 = x i then 1 else 0) * l i (x i) y.2)
  rw [eval_times A D (fun i y => if y = x i then 1 else 0) (fun i => l i (x i)), eval_delta]
  by_cases hx : A.val x = 0
  · simp [hx]
  rw [show D.eval (fun i => l i (x i)) = ∑ j, ∏ i, l i (x i) (fun _ => j) from
    eval_merge_diagonal _ _ _]
  simp only [he, hc _ (hb x hx), mul_ite, mul_one, mul_zero]

/-- Impose all the local sum constraints on the same entries. -/
def sumMasks {τ : Type*} [Fintype τ] (v : τ → ∀ i, A.site i → ℤ) : Raw ι K :=
  {A with val := fun x => if ∀ m, ∑ i ∈ S, v m i (x i) = 0 then A.val x else 0}

end Raw

namespace Tensor
open private log_mul_le from ZilberPink.Spectrum.Transport
variable [Fintype ι] [DecidableEq ι] (A : Raw ι K) (S : Finset ι)

theorem sumMask_le (u : ∀ i, A.site i → ℤ) (B : ℕ) (hS : S.Nonempty)
    (hb : ∀ x, A.val x ≠ 0 → |∑ i ∈ S, u i (x i)| ≤ (B:ℤ)) :
    ofRaw (A.sumMask S u) ≤ ofRaw A * place (Subtype.val : ↥S → ι) (↑(2*B+1 : ℕ)) :=
  restricts.mpr (A.sumMask_restr S u B hS hb)

omit [CharZero K] in
private theorem log_of_le_label (hS : S.Nonempty) (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    {x : Tensor ι K} {n : ℕ} (hn : 0 < n) (hx : x ≤ ofRaw A * place (Subtype.val : ↥S → ι) (↑n)) :
    Real.log (f x) ≤ Real.log (f (ofRaw A)) + width f S * Real.log n := by
  letI := hS.to_subtype
  letI : Nonempty ι := ⟨hS.choose⟩
  have h := (log_mono f hf hx).trans (log_mul_le f hf _ _)
  rwa [place_nat _ f hf hn, Finset.univ_eq_attach, Finset.attach_image_val] at h

theorem sumMask_log (u : ∀ i, A.site i → ℤ) (B : ℕ) (hS : S.Nonempty)
    (hb : ∀ x, A.val x ≠ 0 → |∑ i ∈ S, u i (x i)| ≤ (B:ℤ))
    (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    Real.log (f (ofRaw (A.sumMask S u))) ≤ Real.log (f (ofRaw A)) + width f S * Real.log (2*(B:ℝ)+1) := by
  simpa using log_of_le_label A S hS f hf (by positivity) (sumMask_le A S u B hS hb)

variable {τ : Type*} [Fintype τ] (u : τ → ∀ i, A.site i → ℤ) (B : τ → ℕ)

/-- Successive masks can only shrink the support. Their shared labels
combine to a label of size equal to the product of the individual sizes. -/
theorem sumMasks_le (hS : S.Nonempty)
    (hb : ∀ m x, A.val x ≠ 0 → |∑ i ∈ S, u m i (x i)| ≤ (B m:ℤ)) :
    ofRaw (A.sumMasks S u) ≤ ofRaw A * place (Subtype.val : ↥S → ι) (↑(∏ m, (2*B m+1) : ℕ)) := by
  classical
  letI : Nonempty ι := ⟨hS.choose⟩
  let M (t : Finset τ) : Raw ι K :=
    {A with val := fun x => if ∀ m ∈ t, ∑ i ∈ S, u m i (x i) = 0 then A.val x else 0}
  have H (t : Finset τ) :
      ofRaw (M t) ≤ ofRaw A * place (Subtype.val : ↥S → ι) (↑(∏ m ∈ t, (2*B m+1) : ℕ)) := by
    induction t using Finset.induction with
    | empty => simp [M, place_one]
    | insert m t hm ih =>
      have he : M (insert m t) = (M t).sumMask S (u m) := by
        simp [M, Raw.sumMask, ite_and]
      have ht (x : A.Index) (hx : (M t).val x ≠ 0) : A.val x ≠ 0 := by
        intro h
        exact hx (by simp [M, h])
      rw [he, Finset.prod_insert hm, mul_comm (2*B m+1), Nat.cast_mul, place_mul, ← mul_assoc]
      exact (sumMask_le (M t) S (u m) (B m) hS (fun x hx => hb m x (ht x hx))).trans (bounded.mul ih _)
  simpa only [M, Finset.mem_univ, forall_const, Raw.sumMasks] using H Finset.univ

theorem sumMasks_log (hS : S.Nonempty)
    (hb : ∀ m x, A.val x ≠ 0 → |∑ i ∈ S, u m i (x i)| ≤ (B m:ℤ))
    (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    Real.log (f (ofRaw (A.sumMasks S u))) ≤
      Real.log (f (ofRaw A)) + ∑ m, width f S * Real.log (2*(B m:ℝ)+1) := by
  have hn : 0 < ∏ m, (2*B m+1) := Finset.prod_pos fun _ _ => by positivity
  have h := log_of_le_label A S hS f hf hn (sumMasks_le A S u B hS hb)
  rw [Nat.cast_prod, Real.log_prod (by intros; positivity), Finset.mul_sum] at h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using h

end Tensor
end
end ZilberPink.Spectrum

/-!
## Copying a readable label by local integer tests

This is the consistent-input construction in OpenAI, *Arithmetic
tensor geometry*, “Copying on consistent inputs”. Each of the h
blocks carries h bits. Two further tests sum quadratic expressions
over all blocks. They force the new label to equal the old one and
the auxiliary words to agree at all readers.
-/

namespace ZilberPink.Spectrum.Copy

abbrev Word (h : ℕ) := Fin h → Fin (2^h)
abbrev Mask (h : ℕ) := Fin h ⊕ Bool

variable {h : ℕ}

private def val (i : Word h) (t : Fin h) : ℤ := (i t).val

def target (g : Word h) : Mask h → ℤ
  | .inl t => val g t
  | .inr false => ∑ t, val g t ^ 2
  | .inr true => 0

private def aux (i v : Word h) : Mask h → ℤ
  | .inl t => -val v t
  | .inr false => ∑ t, -2 * val i t * val v t
  | .inr true => ∑ t, val v t ^ 2

variable {R : Type*} [Fintype R] [DecidableEq R]

def reader (a j : R) (i v : Word h) (m : Mask h) : ℤ :=
  aux i v m - if j = a then target i m + Fintype.card R * aux i v m else 0

private theorem total (a : R) (i : R → Word h) (g : Word h) (v : R → Word h) (m : Mask h) :
    target g m + ∑ j, reader a j (i j) (v j) m =
      target g m - target (i a) m + ∑ j, (aux (i j) (v j) m - aux (i a) (v a) m) := by
  simp [reader, Finset.sum_sub_distrib]
  ring

private theorem equal_of_squares {ι : Type*} [Fintype ι] (x y : ι → ℤ)
    (he : ∑ t, (x t - y t)^2 = 0) (t : ι) : x t = y t := by
  have hs := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp he t (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

private theorem word_eq {i g : Word h} (he : ∀ t, val g t = val i t) : g = i :=
  funext fun t => Fin.ext (Nat.cast_injective (he t))

theorem tests_iff (a : R) (i g : Word h) (v : R → Word h) :
    (∀ m, target g m + ∑ j, reader a j i (v j) m = 0) ↔ g = i ∧ ∀ j, v j = v a := by
  simp only [total a (fun _ => i)]
  constructor
  · intro ht
    have hl (t : Fin h) : ∑ j, (val (v j) t - val (v a) t) = val g t - val i t := by
      have hs := ht (.inl t)
      simp only [target, aux, neg_sub_neg, Finset.sum_sub_distrib] at hs
      rw [Finset.sum_sub_distrib]
      linarith
    have hq := ht (.inr false)
    simp only [target, aux, ← Finset.sum_sub_distrib] at hq
    rw [Finset.sum_comm, ← Finset.sum_add_distrib] at hq
    have hg : ∑ t, (val g t - val i t)^2 = 0 := by
      refine (Finset.sum_congr rfl fun t _ => ?_).trans hq
      simp only [← mul_sub, ← Finset.mul_sum, hl]
      ring
    have hi := word_eq (equal_of_squares _ _ hg)
    subst g
    have he := ht (.inr true)
    simp only [target, aux, sub_self, zero_add, ← Finset.sum_sub_distrib] at he
    rw [Finset.sum_comm] at he
    have hz : ∑ t, ∑ j, (val (v j) t - val (v a) t)^2 = 0 := by
      refine (Finset.sum_congr rfl fun t _ => ?_).trans he
      have hsq (j : R) : (val (v j) t - val (v a) t)^2 =
          val (v j) t^2 - val (v a) t^2 - 2 * val (v a) t * (val (v j) t - val (v a) t) := by ring
      simp_rw [hsq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hl, sub_self, mul_zero, sub_zero]
    refine ⟨rfl,fun j => word_eq fun t => ?_⟩
    have hs := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hz t (Finset.mem_univ _)
    exact equal_of_squares _ _ hs j
  · rintro ⟨rfl,hv⟩ m
    simp only [hv, sub_self, Finset.sum_const_zero, add_zero]

def cap : Mask h → ℕ
  | .inl _ => 2^h
  | .inr _ => 2*h*(2^h)^2

def bound (s : ℕ) (m : Mask h) : ℕ := 2*(s+1)*cap m

private theorem digit_le (i : Word h) (t : Fin h) : |val i t| ≤ (2:ℤ)^h := by
  simp only [val, Int.abs_natCast]
  exact_mod_cast (i t).isLt.le

private theorem sum_le {ι : Type*} [Fintype ι] (x : ι → ℤ) (B : ℤ)
    (hx : ∀ i, |x i| ≤ B) : |∑ i, x i| ≤ Fintype.card ι * B := by
  calc
    _ ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun i _ => hx i
    _ = _ := by simp

private theorem mul_le (i v : Word h) (t : Fin h) :
    |val i t * val v t| ≤ ((2:ℤ)^h)^2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul (digit_le i t) (digit_le v t) (abs_nonneg _) (by positivity)

private theorem squares_le (i : Word h) : |∑ t, val i t ^ 2| ≤ 2 * h * ((2:ℤ)^h)^2 := by
  have hs := sum_le (fun t => val i t * val i t) _ (mul_le i i)
  simp only [Fintype.card_fin, ← pow_two] at hs
  linarith only [hs, abs_nonneg (∑ t, val i t ^ 2)]

private theorem target_le (g : Word h) (m : Mask h) : |target g m| ≤ cap m := by
  rcases m with t | (_|_)
  · simpa [target,cap] using digit_le g t
  · simpa [target,cap] using squares_le g
  · simp only [target,abs_zero]; exact Int.natCast_nonneg _

private theorem aux_le (i v : Word h) (m : Mask h) : |aux i v m| ≤ cap m := by
  rcases m with t | (_|_)
  · simpa [aux,cap] using digit_le v t
  · have ht (t : Fin h) : |-2 * val i t * val v t| ≤ 2 * ((2:ℤ)^h)^2 := by
      rw [mul_assoc, abs_mul, abs_neg, abs_two]
      exact mul_le_mul_of_nonneg_left (mul_le i v t) (by norm_num)
    simpa [aux,cap,mul_assoc,mul_left_comm] using sum_le _ _ ht
  · simpa [aux,cap] using squares_le v

/-- The bound holds even when the words read by the different readers disagree. -/
theorem tests_le (a : R) (i : R → Word h) (g : Word h) (v : R → Word h) (m : Mask h) :
    |target g m + ∑ j, reader a j (i j) (v j) m| ≤ bound (Fintype.card R) m := by
  rw [total]
  have hd (j : R) : |aux (i j) (v j) m - aux (i a) (v a) m| ≤ 2*(cap m : ℤ) := by
    refine (abs_sub _ _).trans ?_
    linarith only [aux_le (i j) (v j) m, aux_le (i a) (v a) m]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (sum_le _ _ hd)).trans ?_)
  simp only [bound,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [target_le g m, target_le (i a) m]

end ZilberPink.Spectrum.Copy

/-!
## Cost of the local tests for copying a binary label

Each integer test of absolute size at most B uses a shared
label of size 2B + 1. The logarithm of the product of these
sizes per copied bit tends to log 2.
-/

namespace ZilberPink.Spectrum.Copy
open Filter
open scoped Topology

def size (s h : ℕ) : ℕ := ∏ m : Mask h, (2 * bound s m + 1)

theorem size_pos (s h : ℕ) : 0 < size s h :=
  Finset.prod_pos fun _ _ => Nat.zero_lt_succ _

theorem size_eq (s h : ℕ) :
    size s h = (4*(s+1)*2^h + 1)^h * (8*(s+1)*h*(2^h)^2 + 1)^2 := by
  rw [size, Fintype.prod_sum_type]
  simp only [bound, cap, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
  ring

private theorem estimates (s h : ℕ) (hh : 1 ≤ h) :
    Real.log 2 ≤ Real.log (size s h) / (h:ℝ)^2 ∧
    Real.log (size s h) / (h:ℝ)^2 ≤ Real.log 2 + (3*Real.log (8*(s+1:ℝ)+1)+6*Real.log 2)/h := by
  let Q : ℝ := 2^h
  let C : ℝ := 8*(s+1)+1
  let L : ℝ := 4*(s+1)*Q+1
  let P : ℝ := 8*(s+1)*h*Q^2+1
  have hh' : (1:ℝ) ≤ h := Nat.one_le_cast.mpr hh
  have hQ : (h:ℝ) ≤ Q := by unfold Q; exact_mod_cast h.lt_two_pow_self.le
  have hq : 1 ≤ Q := hh'.trans hQ
  have hC : 1 ≤ C := by unfold C; linarith only [Nat.cast_nonneg (α:=ℝ) s]
  have hL : Q ≤ L ∧ L ≤ C*Q := by
    unfold L C
    have hs := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (zero_le_one.trans hq)
    constructor <;> linarith only [hq,hs]
  have hP : 1 ≤ P ∧ P ≤ C*Q^3 := by
    unfold P C
    refine ⟨le_add_of_nonneg_left (by positivity), ?_⟩
    calc
      _ ≤ 8*(s+1)*Q*Q^2+Q^3 := by gcongr; exact one_le_pow₀ hq
      _ = _ := by ring
  have hl := Real.log_le_log (zero_lt_one.trans_le hq) hL.1
  have hu := Real.log_le_log (zero_lt_one.trans_le (hq.trans hL.1)) hL.2
  have hv := Real.log_le_log (zero_lt_one.trans_le hP.1) hP.2
  have hc := (zero_lt_one.trans_le hC).ne'
  rw [Real.log_mul hc (by positivity)] at hu hv
  rw [Real.log_pow, Nat.cast_ofNat] at hv
  have he : Real.log (size s h) = h * Real.log L + 2 * Real.log P := by
    rw [size_eq]
    push_cast
    change Real.log (L^h * P^2) = _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  rw [show Real.log Q = h * Real.log 2 by exact Real.log_pow _ _] at hl hu hv
  rw [he]
  have hp : (0:ℝ) < h := zero_lt_one.trans_le hh'
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_left hl hp.le, Real.log_nonneg hP.1]
  · change _ ≤ Real.log 2 + (3*Real.log C + 6*Real.log 2)/h
    rw [div_le_iff₀ (sq_pos_of_pos hp), add_mul, pow_two, ← mul_assoc (_ / _), div_mul_cancel₀ _ hp.ne']
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,hv,
      mul_le_mul_of_nonneg_right hh' (Real.log_nonneg hC)]

theorem size_limit (s : ℕ) :
    Tendsto (fun h => Real.log (size s h) / (h:ℝ)^2) atTop (𝓝 (Real.log 2)) := by
  let C := 3*Real.log (8*(s+1:ℝ)+1)+6*Real.log 2
  have ht : Tendsto (fun h : ℕ => Real.log 2 + C/h) atTop (𝓝 (Real.log 2)) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop).const_add (Real.log 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_ge_atTop 1).mono fun h hh => (estimates s h hh).1)
    ((eventually_ge_atTop 1).mono fun h hh => (estimates s h hh).2)

end ZilberPink.Spectrum.Copy
