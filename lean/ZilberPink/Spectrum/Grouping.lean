import ZilberPink.Spectrum.DirectSum
import ZilberPink.Spectrum.Midpoint

/-!
# Local restriction after grouping legs by a map

The fibers may be empty. New legs over empty fibers have one
label. When two tensors are added, that label can forget the
summand, so the general comparison for sums is an inequality.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι τ υ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
  (f : ι → τ) (A B : Raw ι K)

def mergeIndex : (merge f A).Index ≃ A.Index where
  toFun x i := x (f i) ⟨i, rfl⟩
  invFun x _ i := x i
  left_inv x := by
    funext j i
    obtain ⟨i, rfl⟩ := i
    rfl
  right_inv _ := rfl

theorem mergeIndex_at (x : (merge f A).Index) {j : τ} (i : {i // f i = j}) :
    mergeIndex f A x i = x j i := by
  obtain ⟨i, rfl⟩ := i
  rfl

variable [Fintype τ] [Field K]

theorem eval_merge (l : ∀ i, A.site i → K) :
    (merge f A).eval (fun j a => ∏ i : {i // f i = j}, l i (a i)) = A.eval l := by
  unfold eval
  rw [← (mergeIndex f A).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∏ j, ∏ i : {i // f i = j}, l i (x i)) * A.val x = _
  rw [Fintype.prod_fiberwise f (fun i => l i (x i))]

theorem Restr.merge {A B : Raw ι K} (h : A.Restr B) (f : ι → τ) :
    (merge f A).Restr (merge f B) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun j x y => ∏ i : {i // f i = j}, M i (x i) (y i), fun x => ?_⟩
  change A.val (mergeIndex f A x) =
    (Raw.merge f B).eval (fun j y => ∏ i : {i // f i = j}, M i (x j i) (y i))
  simp only [← mergeIndex_at f A x]
  rw [eval_merge f B (fun i => M i (mergeIndex f A x i))]
  exact hM _

theorem merge_times : (merge f (A.times B)).Same ((merge f A).times (merge f B)) :=
  same_of_val (fun j => Equiv.arrowProdEquivProdArrow {i // f i = j}
    (fun i => A.site i) (fun i => B.site i)) (fun _ => rfl)

theorem merge_id : (merge id A).Same A := by
  constructor
  · exact restr_of_val (fun i x => x ⟨i, rfl⟩) (fun _ => rfl)
  exact restr_of_val (fun i x j => (congrArg A.site j.property.symm).mp x) (fun _ => rfl)

theorem merge_comp [Fintype υ] [DecidableEq υ] (g : τ → υ) :
    (merge g (merge f A)).Same (merge (g ∘ f) A) := by
  constructor
  · exact restr_of_val (fun j x i => x ⟨f i, i.property⟩ ⟨i, rfl⟩) (fun _ => rfl)
  exact restr_of_val (fun j x a i => x ⟨i, (congrArg g i.property).trans a.property⟩) (fun _ => rfl)

theorem merge_plus : (merge f (A.plus B)).Restr ((merge f A).plus (merge f B)) := by
  classical
  let δ {X : Type} (a b : X) : K := if a = b then 1 else 0
  let M (j : τ) (x : (merge f (A.plus B)).site j) : ((merge f A).plus (merge f B)).site j → K :=
    Sum.elim (fun a => ∏ i : {i // f i = j}, δ (Sum.inl (a i)) (x i))
      (fun b => ∏ i : {i // f i = j}, δ (Sum.inr (b i)) (x i))
  refine ⟨M, fun x => ?_⟩
  change (A.plus B).val (mergeIndex f (A.plus B) x) =
    ((merge f A).plus (merge f B)).eval (fun j => M j (x j))
  rw [← eval_delta, eval_plus, eval_plus, ← eval_merge f A, ← eval_merge f B]
  simp only [M, Sum.elim_inl, Sum.elim_inr, mergeIndex_at]
  rfl

end
end ZilberPink.Spectrum.Raw

/-!
## Placing a tensor on a finite list of legs

Several legs may be placed together. Unused positions carry a
trivial leg. Placement composes and preserves multiplication
and both restriction orders.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι τ υ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Field K] (f : ι → τ)

def place : Tensor ι K → Tensor τ K :=
  Quotient.map (Raw.merge f) fun _ _ h => ⟨h.1.merge f, h.2.merge f⟩

theorem place_mk (A : Raw ι K) : place f (ofRaw A) = ofRaw (Raw.merge f A) := rfl

theorem place_mono : Monotone (place (K := K) f) :=
  fun x y => Quotient.inductionOn₂ x y fun _ _ h => Raw.Restr.merge h f

theorem place_id (x : Tensor ι K) : place id x = x :=
  Quotient.inductionOn x fun A => eq_iff.mpr (Raw.merge_id A)

theorem place_comp [Fintype υ] [DecidableEq υ] (g : τ → υ) (x : Tensor ι K) :
    place g (place f x) = place (g ∘ f) x :=
  Quotient.inductionOn x fun A => eq_iff.mpr (Raw.merge_comp f A g)

theorem place_zero [Nonempty ι] : place f (0 : Tensor ι K) = 0 := by
  letI : Nonempty τ := Nonempty.map f inferInstance
  exact eq_iff.mpr ((Raw.merge f Raw.zero).zero_iff.mpr (fun _ => rfl))

theorem place_one : place f (1 : Tensor ι K) = 1 := by
  apply eq_iff.mpr
  exact Raw.same_of_val (fun j => Equiv.ofUnique ({i // f i = j} → Unit) Unit) (fun _ => rfl)

theorem place_mul (x y : Tensor ι K) : place f (x*y) = place f x * place f y :=
  Quotient.inductionOn₂ x y fun A B => eq_iff.mpr (Raw.merge_times f A B)

theorem place_add_le (x y : Tensor ι K) : place f (x+y) ≤ place f x + place f y :=
  Quotient.inductionOn₂ x y fun A B => restricts.mpr (Raw.merge_plus f A B)

def placement [Nonempty ι] : Tensor ι K →*₀ Tensor τ K where
  toFun := place f
  map_zero' := place_zero f
  map_one' := place_one f
  map_mul' := place_mul f

theorem place_blocked [Nontrivial ι] [Nontrivial τ] [NumberField K] {x y : Tensor ι K}
    (h : blocked x y) : blocked (place f x) (place f y) := by
  revert h
  exact Quotient.inductionOn₂ x y fun _ _ h => Raw.Blocked.merge h f

end
end ZilberPink.Spectrum.Tensor

/-!
## A binary label shared by a subset of the sites

Inactive sites carry a fixed zero label. Grouping the indices
of a diagonal retains the label on the image of the placement.
-/

namespace ZilberPink.Spectrum.Raw
open private sum_image from ZilberPink.Spectrum.Restriction
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def label (S : Finset ι) (a : Fin 2) (i : ι) : Fin 2 := if i ∈ S then a else 0

open Classical in
def shared (S : Finset ι) : Raw ι K :=
  ⟨fun _ => Fin 2, fun x => ∑ a, if label S a = x then 1 else 0⟩

theorem eval_shared (S : Finset ι) (l : ι → Fin 2 → K) :
    (shared S).eval l = ∑ a, ∏ i, l i (label S a i) := by
  classical
  let f : (ι → Fin 2) → K := fun x => ∏ i, l i (x i)
  change ∑ x, f x * (∑ a, if label S a = x then 1 else 0) = _
  rw [sum_image]
  simp only [mul_one]
  rfl

private theorem push_labels {A B : Raw ι K} (f : ∀ i, B.site i → A.site i)
    (h : ∀ l, A.eval l = B.eval (fun i b => l i (f i b))) : A.Restr B := by
  classical
  exact ⟨fun i a b => if f i b = a then 1 else 0, fun x => (A.eval_delta x).symm.trans (h _)⟩

theorem shared_mono {S T : Finset ι} (h : S ⊆ T) : (shared S : Raw ι K).Restr (shared T) := by
  refine push_labels (fun i a => if i ∈ S then a else (0:Fin 2)) (fun l => ?_)
  rw [eval_shared, eval_shared]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [label, hi, h hi]
  simp [label, hi]

theorem shared_wire (p q : ι) : (shared {p, q} : Raw ι K).Same (wire p q) := by
  refine same_of_eval (fun _ => Equiv.refl _) (fun l => ?_)
  rw [eval_shared, eval_wire]
  simp only [label, spread, Finset.mem_insert, Finset.mem_singleton]
  rfl

variable [Fintype τ] [DecidableEq τ] (f : ι → τ)

theorem eval_merge_diagonal (n : ℕ) (l : ∀ j, ({i // f i = j} → Fin n) → K) :
    (merge f (diagonal n)).eval l = ∑ a, ∏ j, l j (fun _ => a) := by
  classical
  let e : (ι → Fin n) ≃ (merge f (diagonal n : Raw ι K)).Index :=
    ⟨fun x _ i => x i, fun x i => x (f i) ⟨i, rfl⟩, fun _ => rfl, by
      intro x; funext j i; obtain ⟨i, rfl⟩ := i; rfl⟩
  let g (x : ι → Fin n) := ∏ j, l j (fun i => x i)
  unfold eval
  rw [← e.sum_comp]
  change ∑ x, g x * (∑ a, if (fun _ : ι => a) = x then 1 else 0) = _
  rw [sum_image]
  simp only [mul_one]
  rfl

theorem merge_shared : (merge f (diagonal 2 : Raw ι K)).Same (shared (Finset.univ.image f)) := by
  let S := Finset.univ.image f
  have hb (j : τ) (i : {i // f i = j}) : j ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, i.2⟩
  constructor
  · refine push_labels (fun _ a _ => a) (fun l => ?_)
    rw [eval_merge_diagonal, eval_shared]
    refine Finset.sum_congr rfl (fun a _ => Finset.prod_congr rfl (fun j _ => ?_))
    exact congrArg (l j) (funext fun i => by rw [label, if_pos (hb _ i)])
  let t (j : τ) (h : j ∈ S) : {i // f i = j} :=
    ⟨(Finset.mem_image.mp h).choose, (Finset.mem_image.mp h).choose_spec.2⟩
  refine push_labels (fun j a => if h : j ∈ S then a (t j h) else (0:Fin 2)) (fun l => ?_)
  rw [eval_shared, eval_merge_diagonal]
  refine Finset.sum_congr rfl (fun a _ => Finset.prod_congr rfl (fun j _ => ?_))
  rfl

end
end ZilberPink.Spectrum.Raw

/-! ## Width and the binary wire -/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  (f : Tensor ι K →+* ℝ)

def width (S : Finset ι) : ℝ := Real.log (f (ofRaw (Raw.shared S))) / Real.log 2

theorem width_pair (p q : ι) : width f {p, q} = wireDist f p q := by
  unfold width wireDist wire
  rw [eq_iff.mpr (Raw.shared_wire (K := K) p q)]

theorem width_singleton (p : ι) : width f {p} = 0 := by
  simpa [wireDist, wire_self] using width_pair f p p

variable [Nonempty ι] (hf : MonotoneMap (· ≤ ·) f)
include hf

theorem log_nonneg (x : Tensor ι K) : 0 ≤ Real.log (f x) := by
  by_cases h : x = 0
  · simp [h]
  exact Real.log_nonneg (by simpa using hf _ _ (bounded.one h))

theorem log_mono {x y : Tensor ι K} (h : x ≤ y) : Real.log (f x) ≤ Real.log (f y) := by
  by_cases hx : x = 0
  · simpa [hx] using log_nonneg f hf y
  have hp : 1 ≤ f x := by simpa using hf _ _ (bounded.one hx)
  exact Real.log_le_log (zero_lt_one.trans_le hp) (hf _ _ h)

theorem width_nonneg (S : Finset ι) : 0 ≤ width f S :=
  div_nonneg (log_nonneg f hf _) (Real.log_pos (by norm_num)).le

theorem width_mono : Monotone (width f) := fun _ _ h =>
  div_le_div_of_nonneg_right (log_mono f hf (restricts.mpr (Raw.shared_mono h)))
    (Real.log_pos (by norm_num)).le

theorem dist_le_width {S : Finset ι} {p q : ι} (hp : p ∈ S) (hq : q ∈ S) :
    wireDist f p q ≤ width f S := by
  rw [← width_pair]
  exact width_mono f hf (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))

end
end ZilberPink.Spectrum.Tensor
