import ZilberPink.Spectrum.Gathering.Tests

/-!
# Copying a readable bit

The auxiliary registers in OpenAI, *Arithmetic tensor geometry*, “Copying on
consistent inputs”, initially vary freely at the target and the readers.
They are zero elsewhere. The masks will copy the input bit and return
one independent shared bit on the readers.
-/

namespace ZilberPink.Spectrum.Copy
noncomputable section
open Tensor
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  (T : Raw ι K) (S : Finset ι) (a : ↥S) (y : ι)
  (r : ∀ j, T.site j → Fin 2)

/-- Readings need to agree only on nonzero coefficients. -/
def Consistent : Prop :=
  ∀ x, T.val x ≠ 0 → ∀ j : ↥S, r j (x j) = r a (x a)

open Classical in
/-- The original tensor with one extra bit at the target. -/
def copied : Raw ι K :=
  ⟨fun j => T.site j × Fin 2, fun x =>
    if (fun j => (x j).2) = Raw.label {y} (r a (x a).1)
    then T.val (fun j => (x j).1) else 0⟩

def returned := (copied T S a y r).times (Raw.shared S)

abbrev Entry (j : ι) := (T.site j × Fin 2) × Fin 2

def allowed (j : ι) (b : Entry T j) : Prop :=
  (j ≠ y → b.1.2 = 0) ∧ (j ∉ S → b.2 = 0)

open Classical in
def free : Raw ι K :=
  ⟨Entry T, fun x => if ∀ j, allowed T S y j (x j)
    then T.val (fun j => (x j).1.1) else 0⟩

theorem free_restricts : (free T S y).Restr T := by
  classical
  refine ⟨fun j b z => if allowed T S y j b ∧ z = b.1.1 then 1 else 0, fun x => ?_⟩
  by_cases h : ∀ j, allowed T S y j (x j)
  · simp only [h, true_and]
    exact (if_pos h).trans (T.eval_delta _).symm
  rw [show (free T S y).val x = 0 from if_neg h]
  obtain ⟨j, hj⟩ := not_forall.mp h
  symm
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun e => hj e.1), zero_mul]

open Classical in
theorem shared_value (b : ι → Fin 2) :
    (Raw.shared S : Raw ι K).val b = if b = Raw.label S (b a) then 1 else 0 := by
  classical
  change (∑ t, if Raw.label S t = b then (1:K) else 0) = _
  rw [Finset.sum_eq_single (b a)]
  · simp only [eq_comm (a := Raw.label S _)]
  · intro u _ hu
    refine if_neg fun e => hu ?_
    simpa only [Raw.label, if_pos a.property] using congrFun e a
  · simp

def matchesBits (x : ∀ j, Entry T j) : Prop :=
  (x y).1.2 = r a (x a).1.1 ∧ ∀ j : ↥S, (x j).2 = (x a).2

open Classical in
theorem returned_value (x : ∀ j, Entry T j) :
    (returned T S a y r).val x =
      if matchesBits T S a y r x then (free T S y).val x else 0 := by
  classical
  let A := (fun j => (x j).1.2) = Raw.label {y} (r a (x a).1.1)
  let B := (fun j => (x j).2) = Raw.label S (x a).2
  have key : A ∧ B ↔ matchesBits T S a y r x ∧ ∀ j, allowed T S y j (x j) := by
    constructor
    · rintro ⟨e, f⟩
      refine ⟨⟨?_, fun j => ?_⟩, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
      · simpa [Raw.label] using congrFun e y
      · simpa [Raw.label, j.property] using congrFun f j
      · simpa [Raw.label, h] using congrFun e j
      · simpa [Raw.label, h] using congrFun f j
    rintro ⟨⟨e, f⟩, h⟩
    constructor
    · funext j
      by_cases hj : j = y
      · subst j
        simpa [Raw.label] using e
      simpa [Raw.label, hj] using (h j).1 hj
    · funext j
      by_cases hj : j ∈ S
      · simpa [Raw.label, hj] using f ⟨j,hj⟩
      simpa [Raw.label, hj] using (h j).2 hj
  change (if A then T.val _ else 0) * (Raw.shared S : Raw ι K).val (fun j => (x j).2) = _
  rw [shared_value S a]
  change (if A then T.val _ else 0) * (if B then 1 else 0) =
    if matchesBits T S a y r x then (if ∀ j, allowed T S y j (x j)
      then T.val (fun j => (x j).1.1) else 0) else 0
  simp only [mul_ite, mul_one, mul_zero, ← ite_and, show B ∧ A ↔ _ from and_comm.trans key]

end
end ZilberPink.Spectrum.Copy

/-! On a power of the input array, simultaneously imposing the local
integer tests gives the power of the copy with its returned label. -/

namespace ZilberPink.Spectrum.Copy
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  (T : Raw ι K) (S : Finset ι) (a : ↥S) (y : ι)
  (r : ∀ j, T.site j → Fin 2) {h : ℕ}

def pack (h : ℕ) : (Fin (h^2) → Fin 2) ≃ Word h :=
  Fintype.equivOfCardEq (by simp [Word, ← pow_mul, pow_two])

abbrev Entries (h : ℕ) (j : ι) := Fin (h^2) → Entry T j
abbrev Sample (h : ℕ) := ∀ j, Entries T h j

def input (j : ι) (z : Entries T h j) : Word h := pack h fun k => r j (z k).1.1

def output (j : ι) (z : Entries T h j) : Word h := pack h fun k => (z k).1.2

def spare (j : ι) (z : Entries T h j) : Word h := pack h fun k => (z k).2

def localTest (m : Mask h) (j : ι) (z : Entries T h j) : ℤ :=
  (if j = y then target (output T j z) m else 0) +
  if e : j ∈ S then reader a ⟨j,e⟩ (input T r j z) (spare T j z) m else 0

omit [Fintype ι] [Field K] in
theorem tests_sum (m : Mask h) (x : Sample T h) :
    ∑ j ∈ insert y S, localTest T S a y r m j (x j) =
      target (output T y (x y)) m +
        ∑ j : ↥S, reader a j (input T r j (x j)) (spare T j (x j)) m := by
  classical
  unfold localTest
  rw [Finset.sum_add_distrib]
  congr 1
  · simp
  rw [← Finset.sum_subset (Finset.subset_insert y S) (fun _ _ e => dif_neg e),
    ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun j _ => dif_pos j.property

theorem tests_match (hr : Consistent T S a r) (x : Sample T h)
    (hx : ((free T S y).power (h^2)).val x ≠ 0) :
    (∀ m, ∑ j ∈ insert y S, localTest T S a y r m j (x j) = 0) ↔
      ∀ k, matchesBits T S a y r (fun j => x j k) := by
  classical
  have hc (j : ↥S) : input T r j (x j) = input T r a (x a) := by
    refine congrArg (pack h) (funext fun k => hr (fun i => (x i k).1.1) ?_ j)
    intro e
    apply hx
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    change (if ∀ i, allowed T S y i (x i k) then T.val (fun i => (x i k).1.1) else 0) = 0
    rw [e, ite_self]
  simp_rw [tests_sum, hc]
  rw [tests_iff]
  simp only [input, output, spare, Equiv.apply_eq_iff_eq, funext_iff, matchesBits, forall_and]
  exact and_congr Iff.rfl forall_comm

open Classical in
theorem returned_power (hr : Consistent T S a r) (x : Sample T h) :
    ((returned T S a y r).power (h^2)).val x =
      if ∀ m, ∑ j ∈ insert y S, localTest T S a y r m j (x j) = 0
      then ((free T S y).power (h^2)).val x else 0 := by
  classical
  have hv : ((returned T S a y r).power (h^2)).val x =
      if ∀ k, matchesBits T S a y r (fun j => x j k)
      then ((free T S y).power (h^2)).val x else 0 := by
    change (∏ k, (returned T S a y r).val (fun j => x j k)) = _
    simp_rw [returned_value]
    split_ifs with e
    · exact Finset.prod_congr rfl fun k _ => if_pos (e k)
    obtain ⟨k, hk⟩ := not_forall.mp e
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  rw [hv]
  by_cases hx : ((free T S y).power (h^2)).val x = 0
  · rw [hx, ite_self, ite_self]
  simp only [tests_match T S a y r hr x hx]

end
end ZilberPink.Spectrum.Copy

/-!
## The width cost of copying a bit

Copying to a new leg costs at most the *increment* of the
shared-label price. The proof uses an ordinary restriction on
square powers. No positivity or independence of the input
coefficients is needed.
-/

namespace ZilberPink.Spectrum.Copy
noncomputable section
open Tensor Filter
open scoped Topology
open private log_of_le_label from ZilberPink.Spectrum.Gathering.Tests
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
  (T : Raw ι K) (S : Finset ι) (a : ↥S) (y : ι)
  (r : ∀ j, T.site j → Fin 2) (hr : Consistent T S a r)
include hr

theorem batch_le (h : ℕ) :
    ofRaw ((returned T S a y r).power (h^2)) ≤
      ofRaw ((free T S y).power (h^2)) *
        place (Subtype.val : ↥(insert y S) → ι) (size (Fintype.card ↥S) h : Tensor ↥(insert y S) K) := by
  classical
  let D := (free T S y).power (h^2)
  let u := localTest T S a y r (h := h)
  have he : (returned T S a y r).power (h^2) = D.sumMasks (insert y S) u := by
    exact congrArg (fun w => { D with val := w })
      (funext (returned_power T S a y r hr))
  rw [he]
  refine sumMasks_le D (insert y S) u (bound (Fintype.card ↥S)) ⟨y,by simp⟩ fun m x _ => ?_
  unfold u
  rw [tests_sum]
  exact tests_le a _ _ _ m

variable (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
include hf

theorem returned_log :
    Real.log (f (ofRaw (returned T S a y r))) ≤
      Real.log (f (ofRaw T)) + Real.log (f (ofRaw (Raw.shared (insert y S)))) := by
  letI : Nonempty ι := ⟨y⟩
  let s := Fintype.card ↥S
  let c := width f (insert y S)
  have hu := log_mono f hf (restricts.mpr (free_restricts T S y))
  have hu' (h : ℕ) (hh : 0 < h) :
      Real.log (f (ofRaw (returned T S a y r))) ≤
        Real.log (f (ofRaw T)) + c * (Real.log (size s h) / (h:ℝ)^2) := by
    have he := log_of_le_label _ (insert y S) ⟨y,by simp⟩ f hf (size_pos s h)
      (batch_le T S a y r hr h)
    simp only [Tensor.power, map_pow, Real.log_pow, Nat.cast_pow] at he
    have hp : 0 < (h:ℝ)^2 := by positivity
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hp]
    unfold c
    linarith only [he, mul_le_mul_of_nonneg_left hu hp.le]
  have h := ge_of_tendsto (((size_limit s).const_mul c).const_add (Real.log (f (ofRaw T))))
    ((eventually_gt_atTop 0).mono hu')
  simpa only [c, width, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'] using h

/-- The sum of the copy price and the returned label price is at most
the original price plus the price of a label on all participants. -/
theorem copied_log :
    Real.log (f (ofRaw (copied T S a y r))) + Real.log (f (ofRaw (Raw.shared S))) ≤
      Real.log (f (ofRaw T)) + Real.log (f (ofRaw (Raw.shared (insert y S)))) := by
  letI : Nonempty ι := ⟨y⟩
  by_cases hc : f (ofRaw (copied T S a y r)) = 0
  · rw [hc, Real.log_zero]
    exact add_le_add (log_nonneg f hf _)
      (log_mono f hf (restricts.mpr (Raw.shared_mono (Finset.subset_insert y S))))
  have hs : ofRaw (Raw.shared S : Raw ι K) ≠ 0 := by
    refine (nonzero_iff _).mpr ⟨Raw.label S 0, ?_⟩
    rw [shared_value S a, show Raw.label S 0 (a:ι) = 0 by simp [Raw.label], if_pos rfl]
    exact one_ne_zero
  have hp : 1 ≤ f (ofRaw (Raw.shared S)) := by simpa using hf _ _ (bounded.one hs)
  rw [← Real.log_mul hc (zero_lt_one.trans_le hp).ne', ← map_mul]
  exact returned_log T S a y r hr f hf

end
end ZilberPink.Spectrum.Copy
