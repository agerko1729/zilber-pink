import ZilberPink.Spectrum.Products.WireCatalogue

/-!
# Selecting the equation and output slots

An embedding specifies the selected rows in their original
order. Conditioning the output slots on the equation slots
gives the uncorrected volume of this presentation. See §B5 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Finset
noncomputable section

namespace Complement
variable {I V L M : Type*}

def left (a : I ⊕ V ↪ L) : I ↪ L := Function.Embedding.inl.trans a
def right (a : I ⊕ V ↪ L) : V ↪ L := Function.Embedding.inr.trans a

variable [Fintype I] [Fintype V]

def select (a : I ↪ L) : Finset L := univ.map a

@[simp] theorem select_card (a : I ↪ L) : (select a).card = Fintype.card I := card_map _

@[simp] theorem select_id : select (Function.Embedding.refl I) = univ := by simp [select]

theorem select_prod (a : I ↪ L) (b : V ↪ M) :
    select (a.prodMap b) = select a ×ˢ select b := by
  unfold select
  rw [← univ_product_univ,prodMap_map_product]

theorem select_sum [DecidableEq L] (a : I ⊕ V ↪ L) :
    select a = select (left a) ∪ select (right a) := by
  ext x
  simp [select,left,right,Sum.exists]

theorem select_disjoint (a : I ⊕ V ↪ L) : Disjoint (select (left a)) (select (right a)) := by
  refine disjoint_left.mpr fun _ hx hy => ?_
  obtain ⟨i,_,hi⟩ := mem_map.mp hx
  obtain ⟨v,_,hv⟩ := mem_map.mp hy
  exact Sum.inl_ne_inr (a.injective (hi.trans hv.symm))

def selectEquiv (a : I ↪ L) : I ≃ select a :=
  Equiv.ofBijective (fun i => ⟨a i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => a.injective (congrArg Subtype.val h),fun x => by
      obtain ⟨i,_,hi⟩ := mem_map.mp x.property
      exact ⟨i,Subtype.ext hi⟩⟩

end Complement

namespace Presentation.Data
open Complement
variable (P : Data) {I V L : Type} [Fintype I] [Fintype V]
    {D : P.κ → Type} [∀ j, Fintype (D j)] (A : Matrix L (∀ j, D j) ℂ)

theorem slice_select (a : I ↪ L) : P.slice A (select a) = P.rowVolume (A.submatrix a id) :=
  (P.rowVolume_submatrix (A.submatrix (Subtype.val : select a → L) id) (selectEquiv a)).symm

theorem conditional_select [DecidableEq L] (a : I ⊕ V ↪ L) :
    P.slice A (select (Complement.left a) ∪ select (Complement.right a)) -
      P.slice A (select (Complement.left a)) =
        P.eval.ppVolume P.positive P.nonneg P.h P.place D (A.submatrix a id) := by
  rw [← select_sum,P.slice_select,P.slice_select]
  rfl

end Presentation.Data
end
end ZilberPink.Spectrum

/-!
## Indexed volumes in either order of subquotients

Keep the original output coordinates in both factors. The
equation slots depend on the processing order. The bound is
the same for all three choices. See §B5 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Finset
noncomputable section
variable {I J V W U L : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype W]
    [Fintype U] [Fintype L] [DecidableEq U] [DecidableEq L]

namespace Complement
variable (a : I ⊕ V ↪ U) (b : J ⊕ W ↪ L) (k : Order)

def constraints := imposed (select (left a)) (select (right a)) (select (left b)) (select (right b)) k

def retained : ↥(constraints a b k) ⊕ (V × W) ↪ U × L where
  toFun := Sum.elim Subtype.val ((right a).prodMap (right b))
  inj' := by
    have hd := imposed_disjoint _ _ _ _ (select_disjoint a) (select_disjoint b) k
    rw [← select_prod] at hd
    have he (x : constraints a b k) (y : V × W) : x.val ≠ (right a).prodMap (right b) y := by
      intro h
      exact disjoint_left.mp hd x.property (mem_map.mpr ⟨y,mem_univ _,h.symm⟩)
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (he x y h).elim
    · exact (he y x h.symm).elim
    exact congrArg Sum.inr (((right a).prodMap (right b)).injective h)

theorem select_left_retained : select (left (retained a b k)) = constraints a b k := by
  ext x
  simp [select,left,retained]

theorem right_retained : right (retained a b k) = (right a).prodMap (right b) := rfl

end Complement

namespace Presentation.Data
open Complement
variable (P : Data) {D E : P.κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (Q : Frame D U) (R : Frame E L) (a : I ⊕ V ↪ U) (b : J ⊕ W ↪ L) (k : Complement.Order)
local notation "vol" => P.eval.ppVolume P.positive P.nonneg P.h P.place

theorem retained_bound :
    |vol _ ((Q.product R).rows.submatrix (retained a b k) id) -
      (Fintype.card W * vol D (Q.rows.submatrix a id) + Fintype.card V * vol E (R.rows.submatrix b id))| ≤
      24 * (Fintype.card (U × L):ℝ) * (P.allowance (Fintype.card Q.T.β) + P.allowance (Fintype.card R.T.β)) := by
  rw [← P.conditional_select (Q.product R).rows,select_left_retained,right_retained,select_prod]
  have ht := P.conditional_bound Q R _ _ _ _ (select_disjoint a) (select_disjoint b) k
  simp only [productTarget,select_card,P.conditional_select] at ht
  exact ht

end Presentation.Data
end
end ZilberPink.Spectrum

/-!
## Tensor products of two systems of linear equations

The register labels are pairs of the original variable labels.
The order controls which additional equations are imposed.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix Complement
open scoped Kronecker
noncomputable section
variable {γ δ V W : Type} [Fintype γ] [Fintype δ] [Fintype V] [Fintype W] {X : γ → Type}
    {Y : δ → Type} [∀ a, Fintype (X a)] [∀ b, Fintype (Y b)]

namespace System
variable (A : System X V) (B : System Y W) (k : Complement.Order)
local notation "e" => pairRegister X A.μ Y B.μ
local notation "L" => Register X A.μ
local notation "N" => Register Y B.μ

open Classical in
abbrev coords := A.full.complete_basis.choose

open Classical in
abbrev slots := A.full.slots

open Classical in
theorem coords_det : A.coords.det ≠ 0 := A.full.complete_basis.choose_spec.choose_spec.1

open Classical in
theorem coords_rows : A.coords.submatrix A.slots id = A.rows :=
  A.full.complete_basis.choose_spec.choose_spec.2

open Classical in
def multiple : System (paired X Y) (V × W) where
  μ := paired A.μ B.μ
  I := ↥(constraints A.slots B.slots k)
  rows := (A.coords ⊗ₖ B.coords).submatrix (retained A.slots B.slots k) e
  full := by
    have h : Full (A.coords ⊗ₖ B.coords) := by
      apply Matrix.rank_of_isUnit
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_kronecker]
      exact mul_ne_zero (pow_ne_zero _ A.coords_det) (pow_ne_zero _ B.coords_det)
    have hs := h.submatrix (retained A.slots B.slots k).injective
    change Full (((A.coords ⊗ₖ B.coords).submatrix (retained A.slots B.slots k) id).submatrix id e)
    exact (rank_submatrix _ (Equiv.refl _) e).trans hs

end System
end
end ZilberPink.Spectrum.Presentation

/-!
## Realizing products of two variable systems by wire frames

The register permutation and the cloud permutations agree on
basis labels. Therefore the quotient calculation for selected
rows applies to the assigned equations and outputs.
-/

namespace ZilberPink.Spectrum.Presentation.WireCatalogue
open Complement Matrix
noncomputable section
variable (P : Data) (B C : WireCatalogue P.κ) {V W : Type} [Fintype V] [Fintype W]
    (A : System B.X V) (T : System C.X W) (k : Complement.Order)

open Classical in
abbrev assigned := ((B.wires P).blocks A.μ).frame A.full

open Classical in
theorem assigned_rows :
    (B.assigned P A).rows.submatrix A.slots id = (B.data P).assignment A := by
  classical
  unfold Data.assignment
  rw [(B.wires P).copies]
  exact ((B.wires P).blocks A.μ).frame_rows A.full

def permute (j : P.κ) :=
  pairRegister (fun t => B.D t j) A.μ (fun t => C.D t j) T.μ

open Classical in
abbrev jointRows := ((B.assigned P A).product (C.assigned P T)).rows.submatrix
  (retained A.slots T.slots k) id

open Classical in
theorem assignment_multiple :
    ((B.mul C).data P).assignment (A.multiple T k) =
      (B.jointRows P C A T k).submatrix id (Equiv.piCongrRight (B.permute P C A T)) := by
  let e := pairRegister B.X A.μ C.X T.μ
  let f := Equiv.piCongrRight (B.permute P C A T)
  let u := ((B.mul C).wires P).code (paired A.μ T.μ)
  let Q := (B.assigned P A).product (C.assigned P T)
  have he (i) : f (u i) = Q.u (e i) := rfl
  have hv (i) (x) : labels u i x = labels Q.u (e i) (f x) := by
    rw [labels,labels,←he]
    by_cases hx : x = u i <;> simp [hx]
  unfold Data.assignment
  rw [((B.mul C).wires P).copies]
  ext r x
  change (∑ i, Q.G ((retained A.slots T.slots k) r) (e i) * labels u i x) =
    ∑ j, Q.G ((retained A.slots T.slots k) r) j * labels Q.u j (f x)
  rw [← e.sum_comp]
  simp_rw [hv]

@[simp] theorem count_multiple : ((B.mul C).data P).count (A.multiple T k) =
    (B.data P).count A * (C.data P).count T :=
  (Fintype.card_congr (pairIndex A.μ T.μ)).trans (Fintype.card_prod _ _)

@[simp] theorem dimension_multiple : ((B.mul C).data P).dimension (A.multiple T k) =
    (B.data P).dimension A * (C.data P).dimension T :=
  (Fintype.card_congr (pairRegister B.X A.μ C.X T.μ)).trans (Fintype.card_prod _ _)

theorem original_multiple :
    |((B.mul C).data P).original (A.multiple T k) -
      (Fintype.card W * (B.data P).original A + Fintype.card V * (C.data P).original T)| ≤
      24*((B.data P).dimension A:ℝ)*((C.data P).dimension T:ℝ)*
        (P.allowance ((B.data P).count A) + P.allowance ((C.data P).count T)) := by
  classical
  have h := P.retained_bound (B.assigned P A) (C.assigned P T) A.slots T.slots k
  erw [B.assigned_rows,C.assigned_rows,Fintype.card_prod,Nat.cast_mul,← mul_assoc] at h
  unfold Data.original
  rw [B.assignment_multiple]
  erw [P.eval.ppVolume_columns P.positive P.nonneg P.h P.place
    (B.jointRows P C A T k) (B.permute P C A T)]
  exact h

end
end ZilberPink.Spectrum.Presentation.WireCatalogue

/-!
## Joint rows of the minimal product

Every pair of original rows occurs once. When both coordinates
are outputs the pair is an output, and every other pair is an
equation. The register and alphabet permutations identify the
assigned rows with the ordinary product. See §B5 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Matrix Complement
open scoped Kronecker
noncomputable section

namespace Complement
variable {I J V W U L : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype W]
    [Fintype U] [Fintype L] [DecidableEq U] [DecidableEq L]
    (a : I ⊕ V ↪ U) (b : J ⊕ W ↪ L)

private theorem select_minimal : select (retained a b .minimal) = select (a.prodMap b) := by
  rw [select_sum,select_left_retained,right_retained,select_prod,select_prod,select_sum a,select_sum b]
  ext ⟨i,j⟩
  simp only [constraints,imposed,Finset.mem_union,Finset.mem_product]
  tauto

private def jointEquiv : ↥(constraints a b .minimal) ⊕ (V × W) ≃ (I ⊕ V) × (J ⊕ W) :=
  ((selectEquiv (retained a b .minimal)).trans
    (Equiv.subtypeEquivRight fun _ => by rw [select_minimal])).trans (selectEquiv (a.prodMap b)).symm

private theorem jointEquiv_apply (i) :
    a.prodMap b (jointEquiv a b i) = retained a b .minimal i := by
  let x : select (a.prodMap b) := ⟨retained a b .minimal i,by
    rw [← select_minimal]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  exact congrArg Subtype.val ((selectEquiv (a.prodMap b)).apply_symm_apply x)

end Complement

namespace Presentation.System
open Classical
variable {γ δ V W : Type} [Fintype γ] [Fintype δ] [Fintype V] [Fintype W]
    {X : γ → Type} {Y : δ → Type} [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (A : System X V) (B : System Y W)

def joint : (A.multiple B .minimal).I ⊕ (V × W) ≃ (A.I ⊕ V) × (B.I ⊕ W) :=
  jointEquiv A.slots B.slots

theorem joint_apply (i) :
    A.slots.prodMap B.slots (A.joint B i) = retained A.slots B.slots .minimal i :=
  jointEquiv_apply _ _ i

@[simp] theorem joint_out (v : V) (w : W) :
    A.joint B (.inr (v,w)) = (.inr v,.inr w) :=
  (A.slots.prodMap B.slots).injective (A.joint_apply B _)

theorem minimal_rows : (A.multiple B .minimal).rows =
    (A.rows ⊗ₖ B.rows).submatrix (A.joint B) (pairRegister X A.μ Y B.μ) := by
  ext i x
  change (A.coords ⊗ₖ B.coords) (retained A.slots B.slots .minimal i) _ = _
  rw [← A.joint_apply B i,← A.coords_rows,← B.coords_rows]
  rfl

end Presentation.System

namespace Presentation.WireCatalogue
open Classical
variable (P : Data) (T C : WireCatalogue P.κ) {V W : Type} [Fintype V] [Fintype W]
    (A : System T.X V) (B : System C.X W)

theorem minimal_assignment :
    ((T.mul C).data P).assignment (A.multiple B .minimal) =
      (productRows ((T.data P).assignment A) ((C.data P).assignment B)).submatrix
        (A.joint B) (Equiv.piCongrRight (T.permute P C A B)) := by
  rw [T.assignment_multiple, jointRows, Frame.product_rows,← T.assigned_rows,← C.assigned_rows]
  ext i x
  simp only [submatrix_apply,id_eq]
  rw [← A.joint_apply B i]
  rfl

end Presentation.WireCatalogue
end
end ZilberPink.Spectrum
