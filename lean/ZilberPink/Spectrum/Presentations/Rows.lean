import Mathlib.Data.Matrix.ColumnRowPartitioned
import ZilberPink.Spectrum.Volumes.Determinant
import ZilberPink.Spectrum.Volumes.Rank

/-!
# Rectangular matrices as generating tensors

The row labels sit at the hub and the column labels split
among the cloud points. Grouping those labels back preserves
the matrix rank. See §§B1–B2 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {κ I : Type} [Fintype I] (D : κ → Type) [∀ i, Fintype (D i)]
    {K : Type*} (T : Matrix I (∀ i, D i) K)

def rows : Raw (Option κ) K where
  site := Option.rec I D
  finite := Option.rec (inferInstance : Fintype I) (fun i => inferInstanceAs (Fintype (D i)))
  val x := T (x none) (fun i => x (some i))

@[simp] theorem rows_zero_iff [Zero K] : (rows D T).val = 0 ↔ T = 0 := by
  constructor
  · intro h
    ext i j
    exact congrFun h (Option.rec i j)
  rintro rfl
  rfl

variable [DecidableEq κ]

theorem rows_actRow (G : Matrix I I ℂ) (T : Matrix I (∀ i, D i) ℂ) :
    rows D (G*T) = (rows D T).actRow none G := by
  apply congrArg (rows D T).replace
  funext x
  change (G*T) (x none) (fun i => x (some i)) =
    ∑ j, G (x none) j * T (Function.update x none j none) (fun i => Function.update x none j (some i))
  simp [Matrix.mul_apply]

variable [Fintype κ] [Field K]

@[simp] theorem rows_hubRank : (rows D T).hubRank = T.rank := by
  let Y := merge Option.isSome (rows D T)
  let e : Y.site false ≃ I :=
    { toFun x := x ⟨none,rfl⟩
      invFun := by rintro i ⟨_ | k,hk⟩; exact i; cases hk
      left_inv := by intro x; funext k; rcases k with ⟨_ | k,hk⟩; rfl; cases hk
      right_inv _ := rfl }
  let f : Y.site true ≃ (∀ i, D i) :=
    { toFun x i := x ⟨some i,rfl⟩
      invFun := by rintro j ⟨_ | k,hk⟩; cases hk; exact j k
      left_inv := by intro x; funext k; rcases k with ⟨_ | k,hk⟩; cases hk; rfl
      right_inv _ := rfl }
  exact Matrix.rank_submatrix T e f

end
end ZilberPink.Spectrum.Raw

/-!
## Changes of row labels and row basis

An equivalence of labels preserves the price at every hub.
For full row rank, the determinant rule of §B1 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*, also
computes the limit after an invertible change of basis.
-/

namespace ZilberPink.Spectrum
noncomputable section
namespace Raw
variable {κ I J : Type} [Fintype I] [Fintype J] (D : κ → Type) [∀ i, Fintype (D i)]
    {K : Type*} (T : Matrix I (∀ i, D i) K)

theorem rows_submatrix (e : J ≃ I) :
    (rows D (T.submatrix e id)).Relabel (rows D T) :=
  ⟨Option.rec e (fun j => Equiv.refl (D j)), fun _ => rfl⟩

theorem rows_ne_of_rank [Fintype κ] [DecidableEq κ] [Field K] [Nonempty I]
    (hr : T.rank = Fintype.card I) : (rows D T).val ≠ 0 := by
  intro hz
  rw [(rows_zero_iff D T).mp hz, Matrix.rank_zero] at hr
  exact Fintype.card_pos.ne' hr.symm

end Raw

namespace Adelic.Evaluation
open NumberField Filter
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype I]
    (h : κ → ℝ) (D : κ → Type) [∀ i, Fintype (D i)] (v : InfinitePlace K)

local notation "V" => U.hubVolume ht hw (Placement.plane h) v

theorem hubVolume_rows_submatrix [Fintype J] (T : Matrix I (∀ i, D i) ℂ) (e : J ≃ I) :
    V (Raw.rows D (T.submatrix e id)) = V (Raw.rows D T) := by
  unfold hubVolume
  apply congrArg (limUnder atTop)
  funext a
  rw [hubLog, hubLog, U.complex_relabel ht hw ((Placement.plane h).config a) v (Raw.rows_submatrix D T e)]
  change _ - (a+τ/2)*Real.log (Fintype.card J) = _ - (a+τ/2)*Real.log (Fintype.card I)
  rw [Fintype.card_congr e]

include hd in
theorem hubVolume_rows_mul [DecidableEq I] (G : Matrix I I ℂ) (T : Matrix I (∀ i, D i) ℂ)
    (hG : G.det ≠ 0) (hT : T ≠ 0) (hr : T.rank = Fintype.card I) :
    V (Raw.rows D (G*T)) = V (Raw.rows D T) + τ / (Fintype.card I : ℝ) * Real.log ‖G.det‖ := by
  let X := Raw.rows D T
  letI : DecidableEq (X.site none) := (inferInstance : DecidableEq I)
  have hx : X.val ≠ 0 := fun hz => hT ((Raw.rows_zero_iff D T).mp hz)
  have hc := U.fullRank_limit ht hw hd h v X hx ((Raw.rows_hubRank D T).trans hr)
  rw [Raw.rows_actRow]
  exact (U.hubLog_determinant ht hw hd h v X hx hc G hG).limUnder_eq

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Changing output coordinates in a pair of presentations

Keep the two sets of equation rows, take the combination of the
outputs, then retain the left output. At parameter minus one
the new output equation imposes equality of the old outputs.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
noncomputable section

variable {I J V X : Type}

abbrev Source (I J V : Type) := (I ⊕ V) ⊕ (J ⊕ V)
abbrev Target (I J V : Type) := ((I ⊕ J) ⊕ V) ⊕ V

def shuffle : Target I J V ≃ Source I J V where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl i)
    | .inl (.inl (.inr j)) => .inr (.inl j)
    | .inl (.inr v) => .inr (.inr v)
    | .inr v => .inl (.inr v)
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inr (.inl j) => .inl (.inl (.inr j))
    | .inr (.inr v) => .inl (.inr v)
    | .inl (.inr v) => .inr v
  left_inv := by rintro (((_|_)|_)|_) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

def equations (A : Matrix (I ⊕ V) X ℂ) : Matrix I X ℂ := A.submatrix Sum.inl id

def mix (z : ℂ) (A : Matrix (Source I J V) X ℂ) : Matrix (Target I J V) X ℂ
  | .inl (.inr i), x => z*A (.inl (.inr i)) x + A (.inr (.inr i)) x
  | i, x => A (shuffle i) x

def joinRows (z : ℂ) (A : Matrix (Source I J V) X ℂ) := equations (mix z A)

def Full [Fintype I] [Fintype X] (A : Matrix I X ℂ) : Prop := A.rank = Fintype.card I

theorem full_iff [Fintype I] [Fintype X] (A : Matrix I X ℂ) :
    Full A ↔ LinearIndependent ℂ A.row := by
  rw [Full,rank_eq_finrank_span_row,linearIndependent_iff_card_eq_finrank_span,Set.finrank,eq_comm]

theorem Full.submatrix [Fintype I] [Fintype J] [Fintype X] {A : Matrix I X ℂ}
    (h : Full A) {f : J → I} (hf : Function.Injective f) : Full (A.submatrix f id) :=
  (full_iff _).mpr (((full_iff A).mp h).comp f hf)

theorem Full.equations [Fintype I] [Fintype V] [Fintype X] {A : Matrix (I ⊕ V) X ℂ}
    (h : Full A) : Full (equations A) :=
  h.submatrix Sum.inl_injective

variable [Fintype I] [Fintype J] [Fintype V]
    [DecidableEq I] [DecidableEq J] [DecidableEq V]

def shear (z : ℂ) : Matrix (Source I J V) (Source I J V) ℂ :=
  fromBlocks 1 0 (fromBlocks 0 0 0 (z • 1)) 1

theorem shear_det (z : ℂ) : (shear (I:=I) (J:=J) (V:=V) z).det = 1 := by
  rw [shear,det_fromBlocks_zero₁₂,det_one,det_one,mul_one]

theorem mix_eq (z : ℂ) (A : Matrix (Source I J V) X ℂ) :
    mix z A = (shear z * A).submatrix shuffle id := by
  ext (((i|j)|v)|w) x <;>
    simp [mix,shuffle,shear,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

theorem Full.mix [Fintype X] {A : Matrix (Source I J V) X ℂ} (hf : Full A) (z : ℂ) :
    Full (mix z A) := by
  rw [mix_eq]
  apply Full.submatrix _ shuffle.injective
  unfold Full
  rw [rank_mul_eq_right_of_isUnit_det _ _ (by simp [shear_det])]
  exact hf

end
end ZilberPink.Spectrum.Presentation

/-!
## Full presentations

The equation rows are independent and the output is onto
on their kernel exactly when the joint rows are independent.
Composing with a generator of full row rank preserves this
criterion.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
noncomputable section
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

theorem full_iff_surjective (A : Matrix I X ℂ) : Full A ↔ Function.Surjective A.mulVec := by
  change Full A ↔ Function.Surjective A.mulVecLin
  rw [← LinearMap.range_eq_top,Submodule.eq_top_iff_finrank_eq,Module.finrank_pi]
  rfl

theorem full_fromRows_iff (R : Matrix I X ℂ) (S : Matrix V X ℂ) :
    Full (fromRows R S) ↔ Full R ∧ ∀ v, ∃ x, R.mulVec x = 0 ∧ S.mulVec x = v := by
  constructor
  · intro h
    refine ⟨h.equations,fun v => ?_⟩
    obtain ⟨x,hx⟩ := (full_iff_surjective _).mp h (Sum.elim 0 v)
    exact ⟨x,funext fun i => congrFun hx (.inl i),funext fun j => congrFun hx (.inr j)⟩
  rintro ⟨hR,hS⟩
  apply (full_iff_surjective _).mpr
  intro y
  obtain ⟨x,hx⟩ := (full_iff_surjective _).mp hR (y ∘ Sum.inl)
  obtain ⟨z,hz,hs⟩ := hS ((y ∘ Sum.inr) - S.mulVec x)
  refine ⟨z+x,?_⟩
  rw [fromRows_mulVec,mulVec_add,mulVec_add,hz,hx,hs,zero_add,sub_add_cancel]
  funext i
  cases i <;> rfl

theorem full_mul_iff (A : Matrix I X ℂ) {T : Matrix X Y ℂ} (hT : Full T) :
    Full (A*T) ↔ Full A := by
  rw [full_iff_surjective,full_iff_surjective]
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h y
    exact ⟨T.mulVec x,(mulVec_mulVec x A T).trans hx⟩
  intro h y
  obtain ⟨x,hx⟩ := (h.comp ((full_iff_surjective _).mp hT)) y
  exact ⟨x,(mulVec_mulVec x A T).symm.trans hx⟩

theorem Full.mul {A : Matrix I X ℂ} {T : Matrix X Y ℂ} (hA : Full A) (hT : Full T) :
    Full (A*T) := (full_mul_iff A hT).mpr hA

end
end ZilberPink.Spectrum.Presentation

/-!
## A family of disjoint column alphabets

A column of a block carries its block label on every leg.
Testing a linear relation on columns with one common label
isolates the corresponding block of rows.
-/

namespace ZilberPink.Spectrum.Presentation
noncomputable section
variable {κ α : Type} (X : α → Type) (D : α → κ → Type)

def tagAt (t : α) (x : ∀ j, D t j) (j : κ) : Σ u, D u j := ⟨t,x j⟩

theorem tagAt_injective (t : α) : Function.Injective (tagAt D t) := by
  intro x y h
  funext j
  exact eq_of_heq (Sigma.mk.inj (congrFun h j)).2

variable [Fintype κ] [DecidableEq κ] [∀ i j, Fintype (D i j)]
    (A : ∀ t, Matrix (X t) (∀ j, D t j) ℂ)

open Classical in
def stackRows : Matrix (Σ t, X t) (∀ j, Σ t, D t j) ℂ := fun r y =>
  ∑ x, if tagAt D r.1 x = y then A r.1 r.2 x else 0

theorem stackRows_off (t : α) (i : X t) (y : ∀ j, Σ t, D t j) (k : κ) (hk : (y k).fst ≠ t) :
    stackRows X D A ⟨t,i⟩ y = 0 := by
  have he (x) : tagAt D t x ≠ y := fun h => hk (congrArg Sigma.fst (congrFun h k)).symm
  simp [stackRows,he]

@[simp] theorem stackRows_at (t : α) (i : X t) (y : ∀ j, D t j) :
    stackRows X D A ⟨t,i⟩ (tagAt D t y) = A t i y := by
  classical
  simp [stackRows,(tagAt_injective D t).eq_iff]

theorem full_stackRows [Nonempty κ] [Fintype α] [∀ t, Fintype (X t)]
    (ha : ∀ t, Full (A t)) : Full (stackRows X D A) := by
  classical
  rw [full_iff, Fintype.linearIndependent_iff]
  rintro f hf ⟨t,i⟩
  have hi := ha t
  rw [full_iff, Fintype.linearIndependent_iff] at hi
  refine hi (fun j => f ⟨t,j⟩) ?_ i
  funext y
  have hz := congrFun hf (tagAt D t y)
  rw [Fintype.sum_sigma, Finset.sum_apply, Finset.sum_eq_single t] at hz
  · simpa [Finset.sum_apply, Matrix.row] using hz
  · intro u _ hut
    have he (j) := stackRows_off X D A u j (tagAt D t y) (Classical.arbitrary κ) hut.symm
    simp [Finset.sum_apply, Matrix.row,he]
  · simp

end
end ZilberPink.Spectrum.Presentation
