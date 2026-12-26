import ZilberPink.Spectrum.Presentations.Additivity
import ZilberPink.Spectrum.Presentations.Rows

/-!
# Sharing a row space between two tagged generators

Give every column leg a left and a right alphabet. Only
columns with a common tag have nonzero entries. If the
row spaces are disjoint, this is the tensor direct sum.
See §B2 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
noncomputable section

namespace Raw
variable {κ I J : Type} [Fintype κ] [DecidableEq κ]
    (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (A : Matrix I (∀ i, D i) ℂ) (B : Matrix I (∀ i, E i) ℂ)

open Classical in
def tagRows : Matrix I (∀ i, D i ⊕ E i) ℂ := fun r x =>
  (∑ y, if (fun i => Sum.inl (y i)) = x then A r y else 0) +
  (∑ y, if (fun i => Sum.inr (y i)) = x then B r y else 0)

theorem tagRows_off (r : I) (x : ∀ i, D i ⊕ E i)
    (hl : ∀ y : ∀ i, D i, (fun i => Sum.inl (y i)) ≠ x)
    (hr : ∀ y : ∀ i, E i, (fun i => Sum.inr (y i)) ≠ x) :
    tagRows D E A B r x = 0 := by simp [tagRows,hl,hr]

variable [Nonempty κ]

@[simp] theorem tagRows_inl (r : I) (x : ∀ i, D i) :
    tagRows D E A B r (fun i => .inl (x i)) = A r x := by
  classical
  have hl (y : ∀ i, D i) : (fun i => (Sum.inl (y i) : D i ⊕ E i)) =
      (fun i => Sum.inl (x i)) ↔ y = x := by simp [funext_iff]
  have hr (y : ∀ i, E i) : (fun i => Sum.inr (y i)) ≠ (fun i => Sum.inl (x i)) := by
    simp [funext_iff]
  simp [tagRows,hl,hr]

@[simp] theorem tagRows_inr (r : I) (x : ∀ i, E i) :
    tagRows D E A B r (fun i => .inr (x i)) = B r x := by
  classical
  have hr (y : ∀ i, E i) : (fun i => (Sum.inr (y i) : D i ⊕ E i)) =
      (fun i => Sum.inr (x i)) ↔ y = x := by simp [funext_iff]
  have hl (y : ∀ i, D i) : (fun i => Sum.inl (y i)) ≠ (fun i => Sum.inr (x i)) := by
    simp [funext_iff]
  simp [tagRows,hl,hr]

theorem mul_tagRows [Fintype I] (G : Matrix J I ℂ) :
    G * tagRows D E A B = tagRows D E (G*A) (G*B) := by
  ext r x
  by_cases hl : ∃ y : ∀ i, D i, (fun i => Sum.inl (y i)) = x
  · obtain ⟨_,rfl⟩ := hl
    simp [Matrix.mul_apply]
  by_cases hr : ∃ y : ∀ i, E i, (fun i => Sum.inr (y i)) = x
  · obtain ⟨_,rfl⟩ := hr
    simp [Matrix.mul_apply]
  simp [Matrix.mul_apply,tagRows_off D E _ _ _ x (not_exists.mp hl) (not_exists.mp hr)]

theorem tagRows_smul (u v : ℂ) (k : κ) (r : I) (x : ∀ i, D i ⊕ E i) :
    tagRows D E (u • A) (v • B) r x =
      (if (x k).isLeft then u else v) * tagRows D E A B r x := by
  by_cases hl : ∃ y : ∀ i, D i, (fun i => Sum.inl (y i)) = x
  · obtain ⟨_,rfl⟩ := hl
    simp
  by_cases hr : ∃ y : ∀ i, E i, (fun i => Sum.inr (y i)) = x
  · obtain ⟨_,rfl⟩ := hr
    simp
  simp [tagRows_off D E _ _ _ x (not_exists.mp hl) (not_exists.mp hr)]

variable [Fintype I]

open Classical in
omit [Nonempty κ] in
private theorem split_tag {F : Option κ → Type} [∀ i, DecidableEq (F i)]
    (l : ∀ i, (rows D A).site i → F i)
    (x : ∀ i, F i) :
    (∑ y : (rows D A).Index, if (fun i => l i (y i)) = x then (rows D A).val y else 0) =
      ∑ j : I, if l none j = x none then
        ∑ y, if (fun i => l (some i) (y i)) = (fun i => x (some i)) then A j y else 0
      else 0 := by
  let e : I × (∀ i, D i) ≃ (rows D A).Index :=
    (Equiv.piOptionEquivProd (β:=(rows D A).site)).symm
  rw [← e.sum_comp,Fintype.sum_prod_type]
  have he (j : I) (y : ∀ i, D i) : (fun i => l i (e (j,y) i)) = x ↔
      l none j = x none ∧ (fun i => l (some i) (y i)) = (fun i => x (some i)) := by
    constructor
    · exact fun h => ⟨congrFun h none,funext fun i => congrFun h (some i)⟩
    exact fun h => funext (Option.rec h.1 (fun i => congrFun h.2 i))
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : l none j = x none
  · simp only [he,h,true_and,↓reduceIte]
    rfl
  simp [he,h]

omit [Nonempty κ] in
theorem rows_tagRows_plus [Fintype J] (B : Matrix J (∀ i, E i) ℂ) :
    ((rows D A).plus (rows E B)).Relabel
      (rows (fun i => D i ⊕ E i) (tagRows D E (Matrix.fromRows A 0) (Matrix.fromRows 0 B))) := by
  classical
  let X := (rows D A).plus (rows E B)
  let Y := rows (fun i => D i ⊕ E i) (tagRows D E (Matrix.fromRows A 0) (Matrix.fromRows 0 B))
  let e : ∀ i, X.site i ≃ Y.site i := Option.rec (Equiv.refl _) (fun _ => Equiv.refl _)
  refine ⟨e,fun x => ?_⟩
  change ∀ i, (rows D A).site i ⊕ (rows E B).site i at x
  change (∑ y : (rows D A).Index, if (fun i => Sum.inl (y i)) = x then (rows D A).val y else 0) +
    (∑ y : (rows E B).Index, if (fun i => Sum.inr (y i)) = x then (rows E B).val y else 0) =
    tagRows D E (Matrix.fromRows A 0) (Matrix.fromRows 0 B) (x none) (fun i => x (some i))
  rw [split_tag D A (fun _ => Sum.inl) x, split_tag E B (fun _ => Sum.inr) x]
  let t : I ⊕ J := x none
  let z : ∀ i, D i ⊕ E i := fun i => x (some i)
  change (∑ j : I, if Sum.inl j = t then
      ∑ y, if (fun i => Sum.inl (y i)) = z then A j y else 0 else 0) +
    (∑ j : J, if Sum.inr j = t then
      ∑ y, if (fun i => Sum.inr (y i)) = z then B j y else 0 else 0) =
      tagRows D E (Matrix.fromRows A 0) (Matrix.fromRows 0 B) t z
  cases t <;> simp [tagRows]

end Raw

namespace Adelic.Evaluation
open NumberField Raw
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    {κ I : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype I]
    (h : κ → ℝ) (v : InfinitePlace K)
    (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (A : Matrix I (∀ i, D i) ℂ) (B : Matrix I (∀ i, E i) ℂ)
    (u w : ℂ) (hu : ‖u‖ = 1) (hw' : ‖w‖ = 1)

include hu hw' in
theorem complex_tagRows_phase (r : ℝ) :
    let p := U.complexPrice ht hw ((Placement.plane h).config r) v
    p (rows (fun i => D i ⊕ E i) (tagRows D E (u • A) (w • B))) =
      p (rows (fun i => D i ⊕ E i) (tagRows D E A B)) := by
  let k := Classical.arbitrary κ
  let X := rows (fun i => D i ⊕ E i) (tagRows D E A B)
  let b (x : D k ⊕ E k) := if x.isLeft then u else w
  have hb x : ‖b x‖ = 1 := by unfold b; split <;> assumption
  have he : rows (fun i => D i ⊕ E i) (tagRows D E (u • A) (w • B)) =
      X.replace (fun x => b (x (some k)) * X.val x) := by
    apply congrArg X.replace
    funext x
    exact tagRows_smul D E A B u w k (x none) (fun i => x (some i))
  rw [he]
  exact U.complex_unitRow ht hw ((Placement.plane h).config r) v X (some k) b hb

end Adelic.Evaluation

end
end ZilberPink.Spectrum

/-!
## Basis and label changes for total volume

All dimensions use one reference scale. Its correction depends on
the row dimension but is independent of the choice of coordinates.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)

theorem total_relabel {X Y : Raw (Option κ) ℂ} (he : X.Relabel Y) :
    U.total ht hw h v X d = U.total ht hw h v Y d := by
  have hn : Fintype.card (X.site none) = Fintype.card (Y.site none) := by
    obtain ⟨e,_⟩ := he
    exact Fintype.card_congr (e none)
  have hl : U.hubLog ht hw (Placement.plane h) v X = U.hubLog ht hw (Placement.plane h) v Y := by
    funext a
    rw [hubLog,hubLog,hn,U.complex_relabel ht hw ((Placement.plane h).config a) v he]
  simp only [total,hubVolume,rowSize,hn,hl]

variable [Fintype I] (D : κ → Type) [∀ j, Fintype (D j)] (T : Matrix I (∀ j, D j) ℂ)

def rowTotal := U.total ht hw h v (Raw.rows D T) d

theorem rowTotal_submatrix [Fintype J] (e : J ≃ I) :
    U.rowTotal ht hw h v d D (T.submatrix e id) = U.rowTotal ht hw h v d D T :=
  U.total_relabel ht hw h v d (Raw.rows_submatrix D T e)

theorem rowTotal_empty [IsEmpty I] : U.rowTotal ht hw h v d D T = 0 := by
  apply U.total_empty
  change (Fintype.card I : ℝ) = 0
  simp

include hd in
theorem rowTotal_mul [DecidableEq I] (G : Matrix I I ℂ) (hg : G.det ≠ 0)
    (hf : Presentation.Full T) :
    U.rowTotal ht hw h v d D (G*T) = U.rowTotal ht hw h v d D T + τ*Real.log ‖G.det‖ := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    haveI := he
    rw [show G = 1 from Subsingleton.elim _ _]
    simp
  | inr he =>
    haveI := he
    have ht' : T ≠ 0 := (Raw.rows_zero_iff D T).not.mp (Raw.rows_ne_of_rank D T hf)
    unfold rowTotal total
    rw [U.hubVolume_rows_mul ht hw hd h D v G T hg ht' hf]
    change (Fintype.card I:ℝ)*(_+τ/(Fintype.card I:ℝ)*Real.log ‖G.det‖) - _ =
      (Fintype.card I:ℝ)*_ - _ + τ*Real.log ‖G.det‖
    rw [show rowSize (Raw.rows D (G*T)) = rowSize (Raw.rows D T) from rfl]
    have hn : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    field_simp
    ring

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Independent equation and output rows

Synchronized column tags separate the two alphabets even when
all the legs occupy the same position. Restricting to either
tag therefore preserves the tests for row independence.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
noncomputable section
variable {κ I J V : Type} [Fintype κ] [DecidableEq κ]
    (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]

def pair (A : Matrix I (∀ i, D i) ℂ) (B : Matrix J (∀ i, E i) ℂ) :
    Matrix (I ⊕ J) (∀ i, D i ⊕ E i) ℂ :=
  Raw.tagRows D E (fromRows A 0) (fromRows 0 B)

theorem Full.pair [Nonempty κ] [Fintype I] [Fintype J] {A : Matrix I (∀ i, D i) ℂ}
    {B : Matrix J (∀ i, E i) ℂ} (ha : Full A) (hb : Full B) : Full (pair D E A B) := by
  rw [full_iff,Fintype.linearIndependent_iff] at ha hb ⊢
  intro f hf
  have hl : ∑ i, f (.inl i) • A.row i = 0 := by
    funext x
    have hz := congrFun hf (fun j => Sum.inl (x j))
    simpa [Finset.sum_apply, Fintype.sum_sum_type, Matrix.row, Presentation.pair] using hz
  have hr : ∑ i, f (.inr i) • B.row i = 0 := by
    funext x
    have hz := congrFun hf (fun j => Sum.inr (x j))
    simpa [Finset.sum_apply, Fintype.sum_sum_type, Matrix.row, Presentation.pair] using hz
  rintro (i|j)
  · exact ha _ hl i
  exact hb _ hr j

variable (A : Matrix (I ⊕ V) (∀ i, D i) ℂ) (B : Matrix (J ⊕ V) (∀ i, E i) ℂ)
local notation "T" => pair D E A B

theorem equations_join (z : ℂ) :
    equations (joinRows z T) = pair D E (equations A) (equations B) := by
  ext (i|j) x <;> rfl

theorem join_null :
    joinRows 0 T = (pair D E (equations A) B).submatrix (Equiv.sumAssoc I J V) id := by
  ext ((i|j)|v) x
  · rfl
  · rfl
  change 0 * T (.inl (.inr v)) x + T (.inr (.inr v)) x = _
  rw [zero_mul, zero_add]
  rfl

def leftPart (z : ℂ) : Matrix ((I ⊕ J) ⊕ V) (∀ i, D i) ℂ :=
  fromRows (fromRows (equations A) 0) (z • A.submatrix Sum.inr id)

def rightPart : Matrix ((I ⊕ J) ⊕ V) (∀ i, E i) ℂ :=
  fromRows (fromRows 0 (equations B)) (B.submatrix Sum.inr id)

theorem joinRows_eq (z : ℂ) :
    joinRows z T = Raw.tagRows D E (leftPart (J:=J) D A z) (rightPart (I:=I) E B) := by
  ext ((i|j)|v) x
  · rfl
  · rfl
  simp [joinRows, equations, mix, pair, Raw.tagRows, leftPart, rightPart, Finset.mul_sum, mul_ite]
  rfl

end
end ZilberPink.Spectrum.Presentation

/-!
## Volumes of equations and outputs

The same reference dimension is used for the entire system and for
its equation rows. Keeping both outputs, or imposing equality and
retaining one output, gives a square change of determinant of modulus
one.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

local notation "L" => fun j => D j ⊕ E j
local notation "𝒱" => U.rowTotal ht hw h v d

include hd in
theorem rowTotal_pair (A : Matrix I (∀ j, D j) ℂ) (B : Matrix J (∀ j, E j) ℂ)
    (ha : Full A) (hb : Full B) :
    𝒱 L (pair D E A B) = 𝒱 D A + 𝒱 E B := by
  exact (U.total_relabel ht hw h v d (Raw.rows_tagRows_plus D E A B)).symm.trans
    (U.total_plus ht hw hd h v _ _ ((Raw.rows_hubRank D A).trans ha)
      ((Raw.rows_hubRank E B).trans hb) d)

include hd in
theorem rowTotal_mix (T : Matrix (Source I J V) (∀ j, D j) ℂ) (hf : Full T) (z : ℂ) :
    𝒱 D (mix z T) = 𝒱 D T := by
  classical
  rw [mix_eq,U.rowTotal_submatrix,U.rowTotal_mul ht hw hd _ _ _ D _ _ (by simp [shear_det]) hf,
    shear_det,norm_one,Real.log_one,mul_zero,add_zero]

/-- Difference between the total of all rows and that of the equations. -/
def presented (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) :=
  𝒱 D A - 𝒱 D (equations A)

variable (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (B : Matrix (J ⊕ V) (∀ j, E j) ℂ)
    (ha : Full A) (hb : Full B)
local notation "T" => pair D E A B
local notation "q" => U.presented ht hw h v d

include hd ha hb in
theorem presented_null : q L (joinRows 0 T) = q E B := by
  unfold presented
  rw [equations_join,join_null,U.rowTotal_submatrix,
    U.rowTotal_pair ht hw hd h v d _ _ _ _ ha.equations hb,
    U.rowTotal_pair ht hw hd h v d _ _ _ _ ha.equations hb.equations]
  ring

include hd ha hb in
/-- At the same scalar parameter, the equation volume of the mixed
system cancels the volume of the first output and the old equations. -/
theorem presented_sum (z : ℂ) :
    q L (joinRows z T) + q L (mix z T) = q D A + q E B := by
  unfold presented
  rw [equations_join,U.rowTotal_mix ht hw hd _ _ _ _ _ (Full.pair D E ha hb),
    U.rowTotal_pair ht hw hd h v d _ _ _ _ ha hb,
    U.rowTotal_pair ht hw hd h v d _ _ _ _ ha.equations hb.equations]
  unfold joinRows
  ring

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Changing the equations and outputs

Changing the equation basis or adding equations to the
outputs does not change the presented volume. Only the
determinant on the output space contributes.
-/

namespace ZilberPink.Spectrum
open Matrix Presentation
noncomputable section

variable {I V : Type} [Fintype I] [Fintype V]

theorem Presentation.equations_basis {X : Type} (T : Matrix (I ⊕ V) X ℂ)
    (R : Matrix I I ℂ) (L : Matrix V I ℂ) (S : Matrix V V ℂ) :
    equations (fromBlocks R 0 L S * T) = R * equations T := by
  ext i j
  simp [equations,mul_apply,Fintype.sum_sum_type]

variable [DecidableEq I] [DecidableEq V]

theorem Presentation.Full.basis {X : Type} [Fintype X] {T : Matrix (I ⊕ V) X ℂ} (hf : Full T)
    (R : Matrix I I ℂ) (L : Matrix V I ℂ) (S : Matrix V V ℂ) (hr : R.det ≠ 0) (hs : S.det ≠ 0) :
    Full (fromBlocks R 0 L S * T) := by
  unfold Full
  rw [rank_mul_eq_right_of_isUnit_det _ _
    (by rw [det_fromBlocks_zero₁₂]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hr hs))]
  exact hf

namespace Adelic.Evaluation
open NumberField
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ) (D : κ → Type) [∀ i, Fintype (D i)]
    (T : Matrix (I ⊕ V) (∀ i, D i) ℂ) (hf : Full T)
include hd hf

theorem presented_basis (R : Matrix I I ℂ) (L : Matrix V I ℂ) (S : Matrix V V ℂ)
    (hr : R.det ≠ 0) (hs : S.det ≠ 0) :
    U.presented ht hw h v d D (fromBlocks R 0 L S * T) =
      U.presented ht hw h v d D T + τ*Real.log ‖S.det‖ := by
  have hg : (fromBlocks R 0 L S).det ≠ 0 := by
    rw [det_fromBlocks_zero₁₂]
    exact mul_ne_zero hr hs
  unfold presented
  rw [equations_basis,U.rowTotal_mul ht hw hd h v d D T _ hg hf,
    U.rowTotal_mul ht hw hd h v d D _ _ hr hf.equations,
    det_fromBlocks_zero₁₂,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hr) (norm_ne_zero_iff.mpr hs)]
  ring

theorem presented_scale (s : ℝ) :
    U.presented ht hw h v d D (fromBlocks (1 : Matrix I I ℂ) 0 0
      ((Real.exp (s/τ) : ℂ) • (1 : Matrix V V ℂ)) * T) =
      U.presented ht hw h v d D T + (Fintype.card V:ℝ)*s := by
  have hs : ((Real.exp (s/τ) : ℂ) • (1 : Matrix V V ℂ)).det ≠ 0 := by simp
  rw [U.presented_basis ht hw hd h v d D T hf _ _ _ (by simp) hs,det_smul,det_one,mul_one,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_pow,Real.log_exp]
  field_simp

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Split flags and direct sums of presentations

To split the output V ⊕ Z, first keep V alone. Then treat
its rows as equations and keep Z. The intermediate volume
cancels. For a direct sum, collect the two sets of equations
before the two outputs.
-/

namespace ZilberPink.Spectrum
noncomputable section
namespace Presentation
variable {κ I J V Z X : Type}

def flagLast (A : Matrix (I ⊕ (V ⊕ Z)) X ℂ) : Matrix ((I ⊕ V) ⊕ Z) X ℂ :=
  A.submatrix (Equiv.sumAssoc I V Z) id

def flagFirst (A : Matrix (I ⊕ (V ⊕ Z)) X ℂ) : Matrix (I ⊕ V) X ℂ :=
  equations (flagLast A)

theorem equations_flagFirst (A : Matrix (I ⊕ (V ⊕ Z)) X ℂ) :
    equations (flagFirst A) = equations A := rfl

theorem Full.flagLast [Fintype I] [Fintype V] [Fintype Z] [Fintype X]
    {A : Matrix (I ⊕ (V ⊕ Z)) X ℂ} (ha : Full A) : Full (flagLast A) :=
  ha.submatrix (Equiv.sumAssoc I V Z).injective

theorem Full.flagFirst [Fintype I] [Fintype V] [Fintype Z] [Fintype X]
    {A : Matrix (I ⊕ (V ⊕ Z)) X ℂ} (ha : Full A) : Full (flagFirst A) :=
  ha.flagLast.equations

variable [Fintype κ] [DecidableEq κ] (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (B : Matrix (J ⊕ Z) (∀ j, E j) ℂ)

def direct : Matrix ((I ⊕ J) ⊕ (V ⊕ Z)) (∀ j, D j ⊕ E j) ℂ :=
  (pair D E A B).submatrix (Equiv.sumSumSumComm I J V Z) id

theorem equations_direct : equations (direct D E A B) = pair D E (equations A) (equations B) := by
  ext (i|j) x <;> rfl

variable {A B}

theorem Full.direct [Nonempty κ] [Fintype I] [Fintype J] [Fintype V] [Fintype Z]
    (ha : Full A) (hb : Full B) : Full (direct D E A B) :=
  (Full.pair D E ha hb).submatrix (Equiv.sumSumSumComm I J V Z).injective

end Presentation

namespace Adelic.Evaluation
open NumberField Presentation
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J V Z : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V] [Fintype Z]
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
local notation "q" => U.presented ht hw h v d

theorem presented_flag (A : Matrix (I ⊕ (V ⊕ Z)) (∀ j, D j) ℂ) :
    q D A = q D (flagFirst A) + q D (flagLast A) := by
  unfold presented
  rw [equations_flagFirst,flagFirst,flagLast,U.rowTotal_submatrix]
  ring

include hd in
theorem presented_direct (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (B : Matrix (J ⊕ Z) (∀ j, E j) ℂ)
    (ha : Full A) (hb : Full B) :
    q (fun j => D j ⊕ E j) (Presentation.direct D E A B) = q D A + q E B := by
  unfold presented
  rw [equations_direct,Presentation.direct,U.rowTotal_submatrix,
    U.rowTotal_pair ht hw hd h v d D E A B ha hb,
    U.rowTotal_pair ht hw hd h v d D E _ _ ha.equations hb.equations]
  ring

end Adelic.Evaluation
end
end ZilberPink.Spectrum
