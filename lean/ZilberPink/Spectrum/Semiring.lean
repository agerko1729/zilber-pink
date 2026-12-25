import ZilberPink.Spectrum.Restriction
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Rank
import ZilberPink.Spectrum.Comparison

/-!
# Shared labels and ordinary tensor powers

The array on common labels is the sum of the elementary tensors
with that label on every leg. The nth power has a tuple of n
basis labels on each leg.
-/

namespace ZilberPink.Spectrum.Raw
open private sum_image from ZilberPink.Spectrum.Restriction
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

open Classical in
def diagonal (n : ℕ) : Raw ι K :=
  ⟨fun _ => Fin n, fun x => ∑ j, if (fun _ => j) = x then 1 else 0⟩

def power (A : Raw ι K) (n : ℕ) : Raw ι K :=
  ⟨fun i => Fin n → A.site i, fun x => ∏ j, A.val (fun i => x i j)⟩

theorem eval_diagonal (n : ℕ) (l : ι → Fin n → K) :
    (diagonal n).eval l = ∑ j, ∏ i, l i j := by
  classical
  let f : Fin n → ι → Fin n := fun j _ => j
  let g : (ι → Fin n) → K := fun x => ∏ i, l i (x i)
  change ∑ x, g x * (∑ j, if f j = x then 1 else 0) = _
  rw [sum_image]
  simp [g, f]

theorem eval_one (l : ι → Unit → K) : one.eval l = ∏ i, l i () := by
  change ∑ x : ι → Unit, (∏ i, l i (x i)) * 1 = _
  simp

theorem diagonal_zero : (diagonal 0 : Raw ι K).Same zero := by
  refine same_of_val (fun _ => Equiv.equivOfIsEmpty (Fin 0) Empty) fun x => ?_
  simp [diagonal, zero]

theorem diagonal_succ (n : ℕ) : ((diagonal n).plus one : Raw ι K).Same (diagonal (n+1)) := by
  let e : Fin n ⊕ Unit ≃ Fin (n+1) :=
    ((Equiv.refl _).sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  refine same_of_eval (fun _ => e) fun l => ?_
  rw [eval_plus, eval_diagonal, eval_one, eval_diagonal, ←e.sum_comp, Fintype.sum_sum_type]
  simp
  rfl

theorem power_zero (A : Raw ι K) : (A.power 0).Same one := by
  refine same_of_val (fun i => Equiv.ofUnique (Fin 0 → A.site i) Unit) fun x => ?_
  simp [power, one]

theorem power_succ (A : Raw ι K) (n : ℕ) : (A.power (n+1)).Same (A.times (A.power n)) := by
  refine same_of_val (fun i => (Fin.consEquiv (fun _ : Fin (n+1) => A.site i)).symm) fun x => ?_
  exact Fin.prod_univ_succ _

end
end ZilberPink.Spectrum.Raw

/-!
## Scalar and diagonal bounds for finite tensors

A nonzero entry restricts to the unit after rescaling one leg.
Conversely, assign a common label to each entry to express any
array as a restriction of a diagonal.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]

theorem zero_restr (A : Raw ι K) : zero.Restr A :=
  ⟨fun _ _ _ => 0, fun x => Empty.elim (x (Classical.arbitrary ι))⟩

theorem zero_iff (A : Raw ι K) : A.Same zero ↔ ∀ x, A.val x = 0 := by
  constructor
  · rintro ⟨⟨m, h⟩, _⟩ x
    rw [h]
    simp [zero]
  intro h
  exact ⟨⟨fun _ _ _ => 0, fun x => by rw [h x]; simp [zero]⟩, A.zero_restr⟩

theorem one_restr (A : Raw ι K) {x : A.Index} (hx : A.val x ≠ 0) : one.Restr A := by
  classical
  let p := Classical.arbitrary ι
  let c := (A.val x)⁻¹
  refine ⟨fun i _ b => (if i = p then c else 1) * (if b = x i then 1 else 0), fun _ => ?_⟩
  change 1 = ∑ y : A.Index, (∏ i, (if i = p then c else 1) * (if y i = x i then 1 else 0)) * A.val y
  simp only [Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
  simp [c, hx]

theorem restr_diagonal (A : Raw ι K) : A.Restr (diagonal (Fintype.card A.Index)) := by
  classical
  let p := Classical.arbitrary ι
  let n := Fintype.card A.Index
  let e : Fin n ≃ A.Index := (Fintype.equivFin A.Index).symm
  let m (i : ι) (a : A.site i) (b : Fin n) :=
    (if i = p then A.val (e b) else 1) * (if e b i = a then 1 else 0)
  refine ⟨m, fun x => ?_⟩
  change A.val x = (diagonal n).eval (fun i => m i (x i))
  rw [eval_diagonal, ← e.symm.sum_comp]
  simp only [m, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
  simp

end
end ZilberPink.Spectrum.Raw

/-!
## The semiring of finite tensors under linear restriction

The underlying equivalence is mutual local restriction. Its
quotient has a partial order and a commutative semiring structure.
The natural number n is represented by n common labels.
-/

namespace ZilberPink.Spectrum
noncomputable section

instance Raw.setoid (ι : Type) (K : Type*) [Fintype ι] [DecidableEq ι] [Field K] :
    Setoid (Raw ι K) where
  r := Raw.Same
  iseqv := ⟨fun A => ⟨.refl A, .refl A⟩, fun h => ⟨h.2, h.1⟩,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

def Tensor (ι : Type) (K : Type*) [Fintype ι] [DecidableEq ι] [Field K] :=
  Quotient (Raw.setoid ι K)

namespace Tensor
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "T" => Tensor ι K

def ofRaw (A : Raw ι K) : T := Quotient.mk' A

theorem eq_iff {A B : Raw ι K} : ofRaw A = ofRaw B ↔ A.Same B := Quotient.eq

instance : LE T := ⟨Quotient.lift₂ Raw.Restr fun _ _ _ _ h g =>
  propext ⟨fun l => h.2.trans (l.trans g.1), fun l => h.1.trans (l.trans g.2)⟩⟩
theorem restricts {A B : Raw ι K} : ofRaw A ≤ ofRaw B ↔ A.Restr B := Iff.rfl

instance : PartialOrder T where
  le_refl a := Quotient.inductionOn a Raw.Restr.refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => Raw.Restr.trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h g => eq_iff.mpr ⟨h, g⟩

instance : Zero T := ⟨ofRaw Raw.zero⟩
instance : One T := ⟨ofRaw Raw.one⟩
instance : Add T := ⟨Quotient.map₂ Raw.plus fun _ _ h _ _ g => ⟨h.1.plus g.1, h.2.plus g.2⟩⟩
instance : Mul T := ⟨Quotient.map₂ Raw.times fun _ _ h _ _ g => ⟨h.1.times g.1, h.2.times g.2⟩⟩

private theorem add_swap (a b : T) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun A B => eq_iff.mpr (A.plus_comm B)

private theorem mul_swap (a b : T) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun A B => eq_iff.mpr (A.times_comm B)

private theorem distrib (a b c : T) : a * (b+c) = a*b + a*c :=
  Quotient.inductionOn₃ a b c fun A B C => eq_iff.mpr (A.times_plus B C)

instance : CommSemiring T where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun A B C => eq_iff.mpr (A.plus_assoc B C)
  add_comm := add_swap
  add_zero a := Quotient.inductionOn a fun A => eq_iff.mpr A.plus_zero
  zero_add a := (add_swap _ a).trans (Quotient.inductionOn a fun A => eq_iff.mpr A.plus_zero)
  nsmul := nsmulRec
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun A B C => eq_iff.mpr (A.times_assoc B C)
  mul_comm := mul_swap
  mul_one a := Quotient.inductionOn a fun A => eq_iff.mpr A.times_one
  one_mul a := (mul_swap _ a).trans (Quotient.inductionOn a fun A => eq_iff.mpr A.times_one)
  mul_zero a := Quotient.inductionOn a fun A => eq_iff.mpr A.times_zero
  zero_mul a := (mul_swap _ a).trans (Quotient.inductionOn a fun A => eq_iff.mpr A.times_zero)
  left_distrib := distrib
  right_distrib a b c := by rw [mul_swap, distrib, mul_swap c a, mul_swap c b]
  natCast n := ofRaw (Raw.diagonal n)
  natCast_zero := eq_iff.mpr Raw.diagonal_zero
  natCast_succ n := (eq_iff.mpr (Raw.diagonal_succ n)).symm

variable (A B : Raw ι K)

theorem plus : ofRaw (A.plus B) = ofRaw A + ofRaw B := rfl
theorem times : ofRaw (A.times B) = ofRaw A * ofRaw B := rfl
theorem zero : ofRaw (Raw.zero : Raw ι K) = 0 := rfl
theorem one : ofRaw (Raw.one : Raw ι K) = 1 := rfl
theorem diagonal (n : ℕ) : ofRaw (Raw.diagonal n : Raw ι K) = n := rfl

theorem power (n : ℕ) : ofRaw (A.power n) = ofRaw A ^ n := by
  induction n with
  | zero => rw [eq_iff.mpr A.power_zero, one, pow_zero]
  | succ n ih => rw [eq_iff.mpr (A.power_succ n), times, ih, pow_succ']

theorem nonzero_iff [Nonempty ι] : ofRaw A ≠ 0 ↔ ∃ x, A.val x ≠ 0 := by
  rw [Ne, ←zero, eq_iff, A.zero_iff, not_forall]

theorem bounded [Nonempty ι] : Bounded (S := T) (· ≤ ·) where
  refl := le_refl
  trans := le_trans
  add := by
    intro a b h c
    revert h
    exact Quotient.inductionOn₃ a b c fun _ _ C h => Raw.Restr.plus h (.refl C)
  mul := by
    intro a b h c
    revert h
    exact Quotient.inductionOn₃ a b c fun _ _ C h => Raw.Restr.times h (.refl C)
  zero a := Quotient.inductionOn a Raw.zero_restr
  one := by
    intro a
    refine Quotient.inductionOn a fun A h => ?_
    obtain ⟨x, hx⟩ := (nonzero_iff A).mp h
    exact A.one_restr hx
  bound a := Quotient.inductionOn a fun A => ⟨_, A.restr_diagonal⟩

end Tensor
end
end ZilberPink.Spectrum

/-!
## Comparing diagonal tensors by matrix rank

Use one leg for the row label and tie all remaining labels together.
When there are at least two legs, the resulting matrix is the identity.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field K]

private theorem diagonal_entry {m : ℕ} (p : ι) (x y : Fin m) :
    (diagonal m : Raw ι K).val (fun i => if i = p then x else y) = if x = y then 1 else 0 := by
  classical
  obtain ⟨q, hq⟩ := exists_ne p
  have he (a : Fin m) : (fun _ : ι => a) = (fun i => if i = p then x else y) ↔ a = x ∧ x = y := by
    constructor
    · intro h
      have hx : a = x := by simpa using congrFun h p
      have hy : a = y := by simpa [hq] using congrFun h q
      exact ⟨hx, hx.symm.trans hy⟩
    rintro ⟨rfl, rfl⟩
    simp
  simp only [diagonal, he, ite_and]
  simp

theorem diagonal_le {m n : ℕ} (h : (diagonal m : Raw ι K).Restr (diagonal n)) : m ≤ n := by
  classical
  obtain ⟨u, hu⟩ := h
  change ι → Fin m → Fin n → K at u
  let p := Classical.arbitrary ι
  let M : Matrix (Fin m) (Fin n) K := u p
  let N : Matrix (Fin n) (Fin m) K := fun a y => ∏ i ∈ Finset.univ.erase p, u i y a
  have he : M * N = 1 := by
    ext x y
    let w : ι → Fin m := fun i => if i = p then x else y
    have hw : (if x = y then 1 else 0) = (diagonal n).eval (fun i => u i (w i)) :=
      (diagonal_entry p x y).symm.trans (hu w)
    rw [eval_diagonal] at hw
    rw [Matrix.one_apply, hw, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    simp only [M, N, w, if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_erase.mp hi).1]
  have hr := (Matrix.rank_mul_le_left M N).trans M.rank_le_card_width
  simpa only [he, Matrix.rank_one, Fintype.card_fin] using hr

end
end ZilberPink.Spectrum.Raw

/-!
## A uniform multiplicity for tensor powers

For at least two legs, distinct numbers of common labels
cannot collapse. Strict comparison at every monotone real
spectral point forces a single multiplicity to work at all
tensor powers over the given field.
-/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "T" => Tensor ι K

theorem Tensor.exists_monotone [Nontrivial ι] :
    ∃ f : T →+* ℝ, MonotoneMap (· ≤ ·) f :=
  Tensor.bounded.exists_monotone (fun _ _ h => Raw.diagonal_le h)

theorem Raw.power_bound_of_nonzero [Nonempty ι] {A B : Raw ι K} (hB : ∃ x, B.val x ≠ 0)
    (hf : ∀ f : T →+* ℝ, MonotoneMap (· ≤ ·) f → f (ofRaw A) < f (ofRaw B)) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, (A.power n).Restr ((Raw.diagonal c).times (B.power n)) := by
  have h := Tensor.bounded (ι := ι) (K := K)
  obtain ⟨c, hc⟩ := h.power_bound (h.one ((nonzero_iff B).mpr hB)) hf
  refine ⟨c+1, Nat.succ_pos _, fun n => Tensor.restricts.mp ?_⟩
  rw [Tensor.times, Tensor.diagonal, Tensor.power, Tensor.power]
  exact (hc n).trans (h.mul (h.nat (Nat.le_succ c)) _)

theorem Raw.power_bound [Nontrivial ι] {A B : Raw ι K}
    (hf : ∀ f : T →+* ℝ, MonotoneMap (· ≤ ·) f → f (ofRaw A) < f (ofRaw B)) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, (A.power n).Restr ((Raw.diagonal c).times (B.power n)) := by
  obtain ⟨f, hm⟩ := Tensor.exists_monotone (ι := ι) (K := K)
  refine Raw.power_bound_of_nonzero ((nonzero_iff B).mp ?_) hf
  exact ne_of_apply_ne f ((hm _ _ (Tensor.bounded.zero _)).trans_lt (hf f hm)).ne'

end
end ZilberPink.Spectrum
