import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-!
# Finite arrays and local linear restriction

Each leg has its own finite set of basis labels. Restriction
means applying one matrix per leg, from the second array to
the first. Empty label sets are allowed.
-/

namespace ZilberPink.Spectrum
noncomputable section

structure Raw (ι : Type) (K : Type*) where
  site : ι → Type
  [finite : ∀ i, Fintype (site i)]
  val : (∀ i, site i) → K

attribute [instance] Raw.finite

namespace Raw

variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

abbrev Index (A : Raw ι K) := ∀ i, A.site i

def Restr (A B : Raw ι K) : Prop :=
  ∃ m : ∀ i, A.site i → B.site i → K,
    ∀ x, A.val x = ∑ y, (∏ i, m i (x i) (y i)) * B.val y

def zero : Raw ι K := ⟨fun _ => Empty, fun _ => 0⟩
def one : Raw ι K := ⟨fun _ => Unit, fun _ => 1⟩

open Classical in
def plus (A B : Raw ι K) : Raw ι K :=
  ⟨fun i => A.site i ⊕ B.site i, fun x =>
    (∑ y, if (fun i => Sum.inl (y i)) = x then A.val y else 0) +
    (∑ y, if (fun i => Sum.inr (y i)) = x then B.val y else 0)⟩

def times (A B : Raw ι K) : Raw ι K :=
  ⟨fun i => A.site i × B.site i, fun x =>
    A.val (fun i => (x i).1) * B.val (fun i => (x i).2)⟩

end Raw
end
end ZilberPink.Spectrum

/-! ## Evaluating a tensor on one covector per leg -/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def eval (A : Raw ι K) (l : ∀ i, A.site i → K) : K :=
  ∑ x, (∏ i, l i (x i)) * A.val x

open Classical in
theorem eval_delta (A : Raw ι K) (x : A.Index) :
    A.eval (fun i a => if a = x i then 1 else 0) = A.val x := by
  simp [eval, Fintype.prod_boole, ← funext_iff]

private theorem sum_image {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y)
    (v : X → K) (g : Y → K) :
    ∑ y, g y * (∑ x, if f x = y then v x else 0) = ∑ x, g (f x) * v x := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem eval_plus (A B : Raw ι K) (l : ∀ i, (A.plus B).site i → K) :
    (A.plus B).eval l = A.eval (fun i a => l i (.inl a)) + B.eval (fun i b => l i (.inr b)) := by
  classical
  let g (x : ∀ i, A.site i ⊕ B.site i) := ∏ i, l i (x i)
  let f : A.Index → ∀ i, A.site i ⊕ B.site i := fun x i => Sum.inl (x i)
  let h : B.Index → ∀ i, A.site i ⊕ B.site i := fun x i => Sum.inr (x i)
  change ∑ y, g y * ((∑ x, if f x = y then A.val x else 0) +
    (∑ x, if h x = y then B.val x else 0)) = _
  simp only [mul_add, Finset.sum_add_distrib, sum_image]
  rfl

theorem eval_times (A B : Raw ι K) (f : ∀ i, A.site i → K) (g : ∀ i, B.site i → K) :
    (A.times B).eval (fun i a => f i a.1 * g i a.2) = A.eval f * B.eval g := by
  let e : A.Index × B.Index ≃ (A.times B).Index := (Equiv.arrowProdEquivProdArrow ι A.site B.site).symm
  unfold eval
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change (∏ i, f i (x i) * g i (y i)) * (A.val x * B.val y) = _
  rw [Finset.prod_mul_distrib, mul_mul_mul_comm]

end
end ZilberPink.Spectrum.Raw

/-!
## Composition of local linear restrictions

Testing on a product of coordinate covectors recovers each entry.
Contraction against general covectors transfers a local matrix to
each covector by transposition.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {A B C D : Raw ι K}

theorem eval_map (m : ∀ i, A.site i → B.site i → K)
    (h : ∀ x, A.val x = B.eval (fun i => m i (x i))) (l : ∀ i, A.site i → K) :
    A.eval l = B.eval (fun i b => ∑ a, l i a * m i a b) := by
  unfold eval at h ⊢
  simp only [h, Finset.mul_sum, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem Restr.refl (A : Raw ι K) : A.Restr A := by
  classical
  exact ⟨fun _ a b => if b = a then 1 else 0, fun x => (A.eval_delta x).symm⟩

theorem Restr.trans (h : A.Restr B) (h' : B.Restr C) : A.Restr C := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  refine ⟨fun i a c => ∑ b, u i a b * v i b c, fun x => ?_⟩
  exact (hu x).trans (eval_map v hv (fun i => u i (x i)))

theorem Restr.times (h : A.Restr B) (h' : C.Restr D) : (A.times C).Restr (B.times D) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  refine ⟨fun i a b => u i a.1 b.1 * v i a.2 b.2, fun x => ?_⟩
  exact (congrArg₂ (· * ·) (hu (fun i => (x i).1)) (hv (fun i => (x i).2))).trans
    (eval_times B D (fun i => u i (x i).1) (fun i => v i (x i).2)).symm

theorem Restr.plus (h : A.Restr B) (h' : C.Restr D) : (A.plus C).Restr (B.plus D) := by
  classical
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  let δ {X : Type} (a b : X) : K := if b = a then 1 else 0
  let w (i : ι) (a : (A.plus C).site i) : (B.plus D).site i → K := Sum.elim
    (fun b => ∑ z, δ a (.inl z) * u i z b)
    (fun b => ∑ z, δ a (.inr z) * v i z b)
  refine ⟨w, fun x => ?_⟩
  change (A.plus C).val x = (B.plus D).eval (fun i => w i (x i))
  rw [← eval_delta (A.plus C) x, eval_plus, eval_plus, eval_map u hu, eval_map v hv]
  rfl

end
end ZilberPink.Spectrum.Raw

/-!
## Tensor identities under relabeling of the legs

Pointwise equality after a bijection on every leg suffices for
mutual restriction. Evaluation on covectors is convenient for
checking the identities involving direct sums.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {A B : Raw ι K}

def Same (A B : Raw ι K) : Prop := A.Restr B ∧ B.Restr A

theorem restr_of_val (f : ∀ i, A.site i → B.site i)
    (h : ∀ x, A.val x = B.val (fun i => f i (x i))) : A.Restr B := by
  classical
  exact ⟨fun i a b => if b = f i a then 1 else 0, fun x => (h x).trans (B.eval_delta _).symm⟩

theorem same_of_val (e : ∀ i, A.site i ≃ B.site i)
    (h : ∀ x, A.val x = B.val (fun i => e i (x i))) : A.Same B := by
  refine ⟨restr_of_val (fun i => e i) h, restr_of_val (fun i => (e i).symm) fun x => ?_⟩
  rw [h]
  simp

theorem same_of_eval (e : ∀ i, A.site i ≃ B.site i)
    (h : ∀ l, A.eval (fun i a => l i (e i a)) = B.eval l) : A.Same B := by
  classical
  refine same_of_val e fun x => ?_
  rw [← B.eval_delta, ← h]
  simpa only [Equiv.apply_eq_iff_eq] using (A.eval_delta x).symm

variable (A B C : Raw ι K)

theorem plus_comm : (A.plus B).Same (B.plus A) := by
  refine same_of_eval (fun i => Equiv.sumComm (A.site i) (B.site i)) fun l => ?_
  rw [eval_plus, eval_plus]
  exact add_comm _ _

theorem plus_assoc : ((A.plus B).plus C).Same (A.plus (B.plus C)) := by
  refine same_of_eval (fun i => Equiv.sumAssoc (A.site i) (B.site i) (C.site i)) fun l => ?_
  rw [eval_plus, eval_plus, eval_plus, eval_plus]
  exact add_assoc _ _ _

theorem plus_zero : (A.plus zero).Same A := by
  refine same_of_eval (fun i => Equiv.sumEmpty (A.site i) Empty) fun l => ?_
  rw [eval_plus]
  have hz (f) : (zero : Raw ι K).eval f = 0 := by simp [eval, zero]
  rw [hz, add_zero]
  rfl

theorem times_comm : (A.times B).Same (B.times A) := by
  refine same_of_val (fun i => Equiv.prodComm (A.site i) (B.site i)) fun x => ?_
  exact mul_comm _ _

theorem times_assoc : ((A.times B).times C).Same (A.times (B.times C)) := by
  refine same_of_val (fun i => Equiv.prodAssoc (A.site i) (B.site i) (C.site i)) fun x => ?_
  exact mul_assoc _ _ _

theorem times_one : (A.times one).Same A := by
  refine same_of_val (fun i => Equiv.prodUnique (A.site i) Unit) fun x => ?_
  exact mul_one _

theorem times_zero : (A.times zero).Same zero := by
  refine same_of_val (fun i => Equiv.prodEmpty (A.site i)) fun x => ?_
  exact mul_zero _

private theorem eval_left (l : ∀ i, (A.times B).site i → K) :
    (A.times B).eval l = ∑ x, A.val x * B.eval (fun i b => l i (x i, b)) := by
  let e : A.Index × B.Index ≃ (A.times B).Index := (Equiv.arrowProdEquivProdArrow ι A.site B.site).symm
  unfold eval
  rw [←e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem times_plus : (A.times (B.plus C)).Same ((A.times B).plus (A.times C)) := by
  refine same_of_eval (fun i => Equiv.prodSumDistrib (A.site i) (B.site i) (C.site i)) fun l => ?_
  rw [eval_left, eval_plus, eval_left, eval_left, ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_plus, mul_add]
  rfl

end
end ZilberPink.Spectrum.Raw
