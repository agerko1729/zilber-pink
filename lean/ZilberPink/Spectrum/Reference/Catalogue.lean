import ZilberPink.Spectrum.Origin.Wires
import ZilberPink.Spectrum.Presentations.Actions
import ZilberPink.Spectrum.Presentations.Generators

/-!
# Changing cloud alphabets in an assigned presentation

Each operand may use its own bijections on the cloud factors.
Combining the bijections by disjoint union preserves the tags of
both operands. Thus adjoining unused generators preserves the
original and corrected row volumes, including those of a join,
whenever the assignment just relabels the cloud columns.
-/

namespace ZilberPink.Spectrum
open Matrix Presentation
noncomputable section
variable {κ I J V : Type} [Fintype κ] [DecidableEq κ]
    {D D' E E' : κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (D' j)]
    [∀ j, Fintype (E j)] [∀ j, Fintype (E' j)]

omit [Fintype κ] [DecidableEq κ] in
theorem Raw.rows_columns [Fintype I] (A : Matrix I (∀ j, D j) ℂ) (e : ∀ j, D' j ≃ D j) :
    (Raw.rows D' (A.submatrix id (Equiv.piCongrRight e))).Relabel (Raw.rows D A) :=
  ⟨Option.rec (Equiv.refl I) e,fun _ => rfl⟩

theorem Raw.tagRows_columns (A : Matrix I (∀ j, D j) ℂ) (B : Matrix I (∀ j, E j) ℂ)
    (e : ∀ j, D' j ≃ D j) (f : ∀ j, E' j ≃ E j) :
    Raw.tagRows D' E' (A.submatrix id (Equiv.piCongrRight e)) (B.submatrix id (Equiv.piCongrRight f)) =
      (Raw.tagRows D E A B).submatrix id (Equiv.piCongrRight fun j => (e j).sumCongr (f j)) := by
  classical
  ext r x
  let u := Equiv.piCongrRight e
  let v := Equiv.piCongrRight f
  let p := Equiv.piCongrRight fun j => (e j).sumCongr (f j)
  change Raw.tagRows D' E' _ _ r x = Raw.tagRows D E A B r (p x)
  unfold Raw.tagRows
  rw [← u.sum_comp,← v.sum_comp]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
  · exact (p.injective.eq_iff (a:=fun j => .inl (y j)) (b:=x)).symm
  · exact (p.injective.eq_iff (a:=fun j => .inr (y j)) (b:=x)).symm

theorem Presentation.join_columns (A : Matrix (I ⊕ V) (∀ j, D j) ℂ)
    (B : Matrix (J ⊕ V) (∀ j, E j) ℂ) (e : ∀ j, D' j ≃ D j) (f : ∀ j, E' j ≃ E j) :
    joinRows 1 (pair D' E' (A.submatrix id (Equiv.piCongrRight e)) (B.submatrix id (Equiv.piCongrRight f))) =
      (joinRows 1 (pair D E A B)).submatrix id
        (Equiv.piCongrRight fun j => (e j).sumCongr (f j)) := by
  rw [joinRows_eq,joinRows_eq,← Raw.tagRows_columns]
  congr 1 <;> ext ((i|j)|v) x <;> rfl

namespace Adelic.Evaluation
open NumberField
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    [Nonempty κ] [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K) (s : ℝ)

open private ppVolume_correction from ZilberPink.Spectrum.Presentations.Gap in
theorem ppVolume_eq_of_presented {A : Matrix (I ⊕ V) (∀ j, D j) ℂ} {B : Matrix (I ⊕ V) (∀ j, E j) ℂ}
    (he : U.presented ht hw h v s D A = U.presented ht hw h v s E B) :
    U.ppVolume ht hw h v D A = U.ppVolume ht hw h v E B := by
  rw [ppVolume_correction U ht hw h v s D A,ppVolume_correction U ht hw h v s E B,he]

variable (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (B : Matrix (J ⊕ V) (∀ j, E j) ℂ)
    (e : ∀ j, D' j ≃ D j) (f : ∀ j, E' j ≃ E j)
local notation "A'" => Matrix.submatrix A id (Equiv.piCongrRight e)
local notation "B'" => Matrix.submatrix B id (Equiv.piCongrRight f)

theorem presented_columns : U.presented ht hw h v s D' A' = U.presented ht hw h v s D A :=
  congrArg₂ (·-·) (U.total_relabel ht hw h v s (Raw.rows_columns A e))
    (U.total_relabel ht hw h v s (Raw.rows_columns (equations A) e))

theorem ppVolume_columns : U.ppVolume ht hw h v D' A' = U.ppVolume ht hw h v D A :=
  U.ppVolume_eq_of_presented ht hw h v 1 (U.presented_columns ht hw h v 1 A e)

theorem presented_join_columns :
    U.presented ht hw h v s _ (joinRows 1 (pair D' E' A' B')) =
      U.presented ht hw h v s _ (joinRows 1 (pair D E A B)) := by
  rw [join_columns,U.presented_columns]

theorem ppVolume_join_columns :
    U.ppVolume ht hw h v _ (joinRows 1 (pair D' E' A' B')) =
      U.ppVolume ht hw h v _ (joinRows 1 (pair D E A B)) := by
  rw [join_columns,U.ppVolume_columns]

end Adelic.Evaluation

theorem Presentation.Data.assignment_scale_apply (P : Data) [Fintype V] (A : System P.X V)
    (a : ℝ) (r : A.I ⊕ V) (x : ∀ j, Alphabet P.D A.μ j) :
    P.assignment (A.scale a) r x =
      Sum.elim (fun _ => (1:ℂ)) (fun _ => (Real.exp a : ℂ)) r * P.assignment A r x := by
  classical
  let G := fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 ((Real.exp a : ℂ) • (1 : Matrix V V ℂ))
  change (G * A.rows * copies P.X P.D P.generator A.μ) r x = _
  rw [Matrix.mul_assoc]
  change (G * P.assignment A) r x = _
  cases r <;> simp [G,Matrix.mul_apply,Fintype.sum_sum_type,one_apply,ite_mul,mul_ite]

theorem Presentation.Data.original_join (P : Data) [Fintype V] (A B : System P.X V) :
    P.original (A.join B) = P.eval.ppVolume P.positive P.nonneg P.h P.place _
      (joinRows 1 (Presentation.pair (Alphabet P.D A.μ) (Alphabet P.D B.μ)
        (P.assignment A) (P.assignment B))) :=
  P.eval.ppVolume_eq_of_presented P.positive P.nonneg P.h P.place 1 (P.volume_join A B 1)

end
end ZilberPink.Spectrum

/-!
## Adding a zero-height reference to a catalogue

The reference has its own column alphabets. Existing systems use
no copies of it, so each of their columns retains its old label.
See §B3 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Matrix
noncomputable section
variable (P : Data) (y : P.κ) (V : Type)

def referenceSite (j : P.κ) := if j = y then V else Unit

instance [Fintype V] (j : P.κ) : Fintype (P.referenceSite y V j) := by
  unfold referenceSite
  split <;> infer_instance

/-- Read the only site that can carry information. -/
def referenceIndex : (∀ j, P.referenceSite y V j) ≃ V where
  toFun x := cast (by simp [referenceSite]) (x y)
  invFun a j :=
    if h : j = y then cast (by simp [referenceSite,h]) a else cast (by simp [referenceSite,h]) ()
  left_inv x := by
    funext j
    by_cases h : j = y
    · subst j; simp
    haveI : Subsingleton (P.referenceSite y V j) := by rw [referenceSite,if_neg h]; infer_instance
    exact Subsingleton.elim _ _
  right_inv a := by simp

variable [Fintype V] [DecidableEq V]

/-- The additional wire uses the same evaluation, heights and place. -/
def adjoin : Data := { P with
  γ := Option P.γ
  types := inferInstance
  X := Option.rec V P.X
  D := Option.rec (P.referenceSite y V) P.D
  finiteX := Option.rec inferInstance P.finiteX
  finiteD := Option.rec (fun _ => inferInstance) P.finiteD
  generator := Option.rec ((1 : Matrix V V ℂ).submatrix id (P.referenceIndex y V)) P.generator
  full := by
    rintro (_ | t)
    · have h : Full (1 : Matrix V V ℂ) := by simp [Full]
      exact h.columns (P.referenceIndex y V)
    exact P.full t }

theorem adjoin_neutral (hy : P.h y = 0) :
    (P.adjoin y V).Neutral (V:=V) ((P.adjoin y V).wire none) := by
  let Q := P.adjoin y V
  letI : DecidableEq (Q.X none) := inferInstanceAs (DecidableEq V)
  refine ⟨inferInstance,Q.gram_wire_one none (P.referenceIndex y V) rfl,?_⟩
  intro j
  rw [alphabet_wire]
  change P.h j = 0 ∨ Fintype.card (P.referenceSite y V j) = 1
  by_cases h : j = y
  · exact .inl (h ▸ hy)
  have he : P.referenceSite y V j = Unit := if_neg h
  exact .inr ((Fintype.card_congr (Equiv.cast he)).trans (by simp))

private def more {γ : Type} (μ : γ → Type) : Option γ → Type := Option.rec Empty μ

private instance {γ : Type} (μ : γ → Type) [h : ∀ t, Fintype (μ t)] :
    ∀ t, Fintype (more μ t) := Option.rec (inferInstanceAs (Fintype Empty)) (fun t => h t)

private def forgetTag {γ : Type} (μ : γ → Type) : Sigma (more μ) ≃ Sigma μ where
  toFun
    | ⟨none,i⟩ => Empty.elim i
    | ⟨some t,i⟩ => ⟨t,i⟩
  invFun k := ⟨some k.1,k.2⟩
  left_inv := by rintro ⟨_|t,i⟩; exact Empty.elim i; rfl
  right_inv _ := rfl

private def forget {γ : Type} (X : Option γ → Type) (μ : γ → Type) :
    Register X (more μ) ≃ Register (fun t => X (some t)) μ where
  toFun
    | ⟨⟨none,i⟩,_⟩ => Empty.elim i
    | ⟨⟨some t,i⟩,x⟩ => ⟨⟨t,i⟩,x⟩
  invFun r := ⟨⟨some r.1.1,r.1.2⟩, r.2⟩
  left_inv := by rintro ⟨⟨_|t,i⟩,x⟩; exact Empty.elim i; rfl
  right_inv _ := rfl

variable {V} (A : System P.X V)
local notation "Q" => P.adjoin y V

/-- Use the same equations and outputs in the enlarged catalogue. -/
def extend : System (Q).X V where
  I := A.I
  μ := more A.μ
  rows := A.rows.submatrix id (forget (Q).X A.μ)
  full := A.full.columns (forget (Q).X A.μ)

@[simp] theorem extend_count : (Q).count (P.extend y A) = P.count A :=
  Fintype.card_congr (forgetTag A.μ)

@[simp] theorem extend_dimension : (Q).dimension (P.extend y A) = P.dimension A :=
  Fintype.card_congr (forget (Q).X A.μ)

/-- Forget the optional label at each cloud site separately. -/
def extendAlphabet (j : P.κ) : Alphabet (Q).D (P.extend y A).μ j ≃ Alphabet P.D A.μ j :=
  forget (fun t => (Q).D t j) A.μ

theorem extend_assignment :
    (Q).assignment (P.extend y A) =
      (P.assignment A).submatrix id (Equiv.piCongrRight (P.extendAlphabet y A)) := by
  classical
  let e : Register (Q).X (P.extend y A).μ ≃ Register P.X A.μ := forget (Q).X A.μ
  let f := Equiv.piCongrRight (P.extendAlphabet y A)
  have he : copies (Q).X (Q).D (Q).generator (P.extend y A).μ =
      (copies P.X P.D P.generator A.μ).submatrix e f := by
    ext ⟨⟨_|t,i⟩,x⟩ z
    · exact Empty.elim i
    simp only [submatrix_apply,copies,stackRows]
    refine Finset.sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    exact f.injective.eq_iff.symm
  unfold assignment
  rw [he]
  exact submatrix_mul_equiv A.rows _ id e f

theorem extend_scale (a : ℝ) : P.extend y (A.scale a) = (P.extend y A).scale a := rfl

theorem extend_change (g : Matrix V V ℂ) (hg : g.det ≠ 0) :
    P.extend y (A.change g hg) = (P.extend y A).change g hg := rfl

end
end ZilberPink.Spectrum.Presentation.Data

/-!
## Preserving the metric when the catalogue grows

Existing systems make no use of the extra wire. Their individual
and joined volumes are unchanged before taking any limit. Thus
adjoining the reference preserves all shifted gains, even when
the original volumes do not have finite limits.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter
noncomputable section
namespace Data
variable (P : Data) (y : P.κ) {V : Type} [Fintype V] [DecidableEq V] (A B : System P.X V)
local notation "Q" => P.adjoin y V

theorem original_extend : (Q).original (P.extend y A) = P.original A := by
  unfold original
  rw [P.extend_assignment]
  exact P.eval.ppVolume_columns P.positive P.nonneg P.h P.place (P.assignment A) (P.extendAlphabet y A)

theorem original_extend_join :
    (Q).original ((P.extend y A).join (P.extend y B)) = P.original (A.join B) := by
  rw [original_join,original_join,P.extend_assignment,P.extend_assignment]
  exact P.eval.ppVolume_join_columns P.positive P.nonneg P.h P.place
    (P.assignment A) (P.assignment B) (P.extendAlphabet y A) (P.extendAlphabet y B)

end Data

variable {α : Type*} {l : Filter α} (M : Scales l) (V : α → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (y : ∀ i, (M.P i).κ)

def Scales.adjoin : Scales l where
  P i := (M.P i).adjoin (y i) (V i)
  s := M.s
  pos := M.pos
  B := M.B
  large := M.large
  sizes := M.sizes

namespace Family
variable {M V} (A B : Family M V)
local notation "N" => M.adjoin V y
local notation "C" => M.calculus V
local notation "D" => Scales.calculus N V

def extend : Family N V where
  sys i := (M.P i).extend (y i) (A.sys i)
  size := by
    obtain ⟨c,k,h⟩ := A.size
    refine ⟨c,k,h.mono fun i hi => ?_⟩
    simpa only [Scales.adjoin,Data.extend_count,Data.extend_dimension] using hi

theorem extend_shift (r : ℝ) : (A.shift r).extend y = (A.extend y).shift r :=
  Family.ext _ _ (funext fun i => (M.P i).extend_scale _ _ _)

theorem extend_change (g : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0) :
    (A.change g hg).extend y = (A.extend y).change g hg :=
  Family.ext _ _ (funext fun i => (M.P i).extend_change _ _ _ (hg i))

theorem gap_extend : (D).gap (A.extend y) (B.extend y) = (C).gap A B := by
  change ((A.extend y).join (B.extend y)).value - (B.extend y).value = (A.join B).value - B.value
  unfold value
  rw [← map_sub,← map_sub]
  apply congrArg (Asymptotic.mk l)
  funext i
  exact congrArg₂ (fun a b => a / M.s i - b / M.s i)
    ((M.P i).original_extend_join (y i) (A.sys i) (B.sys i)) ((M.P i).original_extend (y i) (B.sys i))

def extendMap : (C).Space →o (D).Space := (C).lift (D) (fun A => A.extend y)
  (fun {A B} h => ((D).le_iff_gap _ _).mpr ((gap_extend y A B).trans (((C).le_iff_gap _ _).mp h)))

@[simp] theorem extendMap_point : extendMap y ((C).point A) = (D).point (A.extend y) := rfl

end Family

namespace Scales
variable {L : Ultrafilter α} (P : Scales (L : Filter α)) (V : α → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (y : ∀ i, (P.P i).κ)
    {R : ℝ} (hR : 0 < R) (hs : ∀ i, P.s i = Fintype.card (V i)*R)
local notation "U" => P.adjoin V y
local notation "C" => P.calculus V
local notation "S" => P.shifted V hR hs
local notation "T" => Scales.shifted V U hR hs

def embed : (S).CallMap T where
  map := Family.extendMap y
  call x z r := by
    obtain ⟨A,rfl⟩ := (C).point_surjective x
    obtain ⟨B,rfl⟩ := (C).point_surjective z
    simp only [Family.extendMap_point,call_point,← Family.extend_shift,Family.gap_extend]

theorem embed_change (g : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0) (x : (C).Space) :
    (P.embed V y hR hs).map (Family.changeMap g hg x) =
      Family.changeMap g hg ((P.embed V y hR hs).map x) := by
  obtain ⟨A,rfl⟩ := (C).point_surjective x
  exact congrArg ((U).calculus V).point (Family.extend_change y A g hg)

def neutral : Family U V := (U).wire (fun _ => none) hR hs

theorem neutral_at (i : α) (hi : (P.P i).h (y i) = 0) :
    ((U).P i).Neutral ((P.neutral V y hR hs).sys i) :=
  (P.P i).adjoin_neutral (y i) (V i) hi

end Scales
end
end ZilberPink.Spectrum.Presentation
