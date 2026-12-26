import ZilberPink.Spectrum.Products.Rows

/-!
# Joining presentations with a common tensor factor

Distribute the extra coordinates over the two tags at each
cloud site and over the equation slots. The outputs keep their
order. This is the tag identification for fixed generators in
§B4 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Matrix Presentation
noncomputable section
variable {κ I J V W : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {D E H : κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (E j)] [∀ j, Fintype (H j)]

theorem Presentation.join_tensor (A : Matrix (I ⊕ V) (∀ j, D j) ℂ)
    (B : Matrix (J ⊕ V) (∀ j, E j) ℂ) (G : Matrix W (∀ j, H j) ℂ) :
    (joinRows 1 (pair _ _ (tensorRows A G) (tensorRows B G))).submatrix
      ((Equiv.sumProdDistrib I J W).sumCongr (Equiv.refl (V × W)))
      (Equiv.piCongrRight fun j => Equiv.sumProdDistrib (D j) (E j) (H j)) =
      tensorRows (joinRows 1 (pair D E A B)) G := by
  rw [joinRows_eq,joinRows_eq]
  let p := Equiv.piCongrRight fun j => Equiv.sumProdDistrib (D j) (E j) (H j)
  ext r x
  let y := fun j => (x j).1
  let z := fun j => (x j).2
  change Raw.tagRows _ _ _ _ _ (p x) = Raw.tagRows D E _ _ _ y * G _ z
  by_cases hl : ∃ t : ∀ j, D j, (fun j => Sum.inl (t j)) = y
  · obtain ⟨t,ht⟩ := hl
    have he : p x = fun j => Sum.inl (t j,z j) := by
      rw [show x = fun j => (y j,z j) from rfl,← ht]
      rfl
    rw [he,← ht,Raw.tagRows_inl,Raw.tagRows_inl]
    simp only [leftPart,one_smul]
    rcases r with ⟨i|j,w⟩|⟨v,w⟩
    · rfl
    · exact (zero_mul _).symm
    rfl
  by_cases hr : ∃ t : ∀ j, E j, (fun j => Sum.inr (t j)) = y
  · obtain ⟨t,ht⟩ := hr
    have he : p x = fun j => Sum.inr (t j,z j) := by
      rw [show x = fun j => (y j,z j) from rfl,← ht]
      rfl
    rw [he,← ht,Raw.tagRows_inr,Raw.tagRows_inr]
    rcases r with ⟨i|j,w⟩|⟨v,w⟩
    · exact (zero_mul _).symm
    · rfl
    rfl
  rw [Raw.tagRows_off D E _ _ _ y (not_exists.mp hl) (not_exists.mp hr),zero_mul]
  apply Raw.tagRows_off
  · intro t ht
    exact hl ⟨_,congrArg (fun a => fun j => (a j).1) (p.symm_apply_eq.mpr ht)⟩
  intro t ht
  exact hr ⟨_,congrArg (fun a => fun j => (a j).1) (p.symm_apply_eq.mpr ht)⟩

namespace Adelic.Evaluation
open NumberField
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {ω : Config ℂ → ℝ} {F : ModularFamily K ω} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ ω C)
    [Fintype I] [Fintype J] [Fintype V] [Fintype W]
    (h : κ → ℝ) (v : InfinitePlace K)

theorem ppVolume_equations (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (e : J ≃ I) :
    U.ppVolume ht hw h v D (A.submatrix (e.sumCongr (Equiv.refl V)) id) =
      U.ppVolume ht hw h v D A := by
  simp only [ppVolume]
  rw [show equations (A.submatrix (e.sumCongr (Equiv.refl V)) id) =
    (equations A).submatrix e id from rfl,U.hubVolume_rows_submatrix,U.hubVolume_rows_submatrix]
  change (Fintype.card (J ⊕ V) : ℝ) * _ - Fintype.card J * _ =
    (Fintype.card (I ⊕ V) : ℝ) * _ - Fintype.card I * _
  rw [Fintype.card_congr (e.sumCongr (Equiv.refl V)),Fintype.card_congr e]

theorem ppVolume_join_tensor (A : Matrix (I ⊕ V) (∀ j, D j) ℂ)
    (B : Matrix (J ⊕ V) (∀ j, E j) ℂ) (G : Matrix W (∀ j, H j) ℂ) :
    U.ppVolume ht hw h v _ (joinRows 1 (pair _ _ (tensorRows A G) (tensorRows B G))) =
      U.ppVolume ht hw h v _ (tensorRows (joinRows 1 (pair D E A B)) G) := by
  let T := joinRows 1 (pair _ _ (tensorRows A G) (tensorRows B G))
  let e := Equiv.sumProdDistrib I J W
  let f := fun j => Equiv.sumProdDistrib (D j) (E j) (H j)
  rw [← join_tensor]
  exact ((U.ppVolume_columns ht hw h v (T.submatrix (e.sumCongr (Equiv.refl _)) id) f).trans
    (U.ppVolume_equations ht hw h v T e)).symm

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Tensoring a catalogue by a fixed generator

The tensor factor accompanies every variable, equation and
output. Each cloud site retains its old variable tag. See §B4
of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
open scoped Kronecker
noncomputable section

def tensorRegister {γ : Type} (X μ : γ → Type) (W : Type) :
    Register (fun t => X t × W) μ ≃ Register X μ × W where
  toFun r := (⟨r.1,r.2.1⟩,r.2.2)
  invFun r := ⟨r.1.1,r.1.2,r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Data
variable (P : Data) {W : Type} [Fintype W] (E : P.κ → Type) [∀ j, Fintype (E j)]
    (G : Matrix W (∀ j, E j) ℂ) (hG : Full G)

def tensor : Data := { P with
  X t := P.X t × W
  D t j := P.D t j × E j
  finiteX := fun _ => inferInstance
  finiteD := fun _ _ => inferInstance
  generator t := productRows (P.generator t) G
  full t := (P.full t).productRows hG }

variable [DecidableEq W] {V : Type} [Fintype V] (A : System P.X V)
local notation "Q" => P.tensor E G hG
local notation "e" => tensorRegister P.X A.μ W
local notation "r" => Equiv.symm (Equiv.sumProdDistrib A.I V W)

def liftTensor : System (Q).X (V × W) where
  μ := A.μ
  I := A.I × W
  rows := (A.rows ⊗ₖ (1 : Matrix W W ℂ)).submatrix r e
  full := by
    have h : Full (1 : Matrix W W ℂ) := by simp [Full]
    exact ((A.full.kronecker h).columns e).submatrix (r).injective

local notation "B" => P.liftTensor E G hG A

@[simp] theorem liftTensor_count : (Q).count B = P.count A := rfl

@[simp] theorem liftTensor_dimension : (Q).dimension B = P.dimension A * Fintype.card W :=
  (Fintype.card_congr e).trans (Fintype.card_prod _ _)

private theorem scale_entry (t : ℝ) (i : A.I ⊕ V) (x : Register P.X A.μ) :
    (A.scale t).rows i x = Sum.elim (fun _ => 1) (fun _ => (Real.exp t : ℂ)) i * A.rows i x := by
  classical
  change (fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 ((Real.exp t : ℂ) • (1 : Matrix V V ℂ)) * A.rows) i x = _
  cases i <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,one_apply,ite_mul,mul_ite]

theorem liftTensor_scale (t : ℝ) : P.liftTensor E G hG (A.scale t) = (B).scale t := by
  unfold liftTensor System.scale
  congr 1
  change (P.liftTensor E G hG (A.scale t)).rows = ((B).scale t).rows
  ext i x
  rw [scale_entry (Q) B]
  change (A.scale t).rows ((r) i).1 ((e) x).1 * (1 : Matrix W W ℂ) ((r) i).2 ((e) x).2 = _
  rw [scale_entry P A,mul_assoc]
  cases i <;> rfl

def tensorAlphabet (j : P.κ) : Alphabet (Q).D (B).μ j ≃ Alphabet P.D A.μ j × E j :=
  tensorRegister (fun t => P.D t j) A.μ (E j)

local notation "f" => Equiv.piCongrRight (P.tensorAlphabet E G hG A)
local notation "g" => Equiv.trans f (Equiv.arrowProdEquivProdArrow P.κ (Alphabet P.D A.μ) E)
local notation "C" => copies P.X P.D P.generator A.μ

private theorem liftTensor_copies :
    copies (Q).X (Q).D (Q).generator (B).μ = (C ⊗ₖ G).submatrix e g := by
  classical
  ext ⟨t,i,w⟩ y
  letI : DecidableEq (Sigma A.μ) := Classical.decEq _
  letI : DecidableEq (Sigma (B).μ) := Classical.decEq _
  let D₀ := fun t : Sigma A.μ => P.D t.1
  let D₁ := fun t : Sigma A.μ => fun j => D₀ t j × E j
  let π := (Equiv.arrowProdEquivProdArrow P.κ (D₀ t) E).symm
  let z := (g) y
  change _ = (C) ⟨t,i⟩ z.1 * G w z.2
  unfold copies stackRows
  erw [← π.sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he (u : ∀ j, E j) : tagAt D₁ t (π (x,u)) = y ↔ tagAt D₀ t x = z.1 ∧ u = z.2 :=
    (g).injective.eq_iff.symm.trans Prod.ext_iff
  rw [Fintype.sum_eq_single z.2]
  · rw [ite_mul,zero_mul]
    exact if_congr ((he _).trans (and_iff_left rfl)) rfl rfl
  exact fun u hu => if_neg fun h => hu ((he u).mp h).2

/-- The assignment of the lifted system is the product assignment
with the variable tag moved onto the original alphabet. -/
theorem liftTensor_assignment :
    (Q).assignment B = (tensorRows (P.assignment A) G).submatrix id f := by
  unfold assignment
  rw [liftTensor_copies]
  change ((A.rows ⊗ₖ (1 : Matrix W W ℂ)).submatrix r e) * ((C ⊗ₖ G).submatrix e g) = _
  rw [submatrix_mul_equiv,← mul_kronecker_mul,Matrix.one_mul]
  rfl

end Data
end
end ZilberPink.Spectrum.Presentation

/-!
## Tensoring a presentation with a fixed generator

For each index, the total volume has an additive term that
depends only on the spectator and the output dimension. It
cancels exactly in the gain on taking a join, before any
cloud or replica limit. See §B4 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter
noncomputable section

/-- The additional factor need not be neutral. -/
structure Factor (P : Data) where
  W : Type
  E : P.κ → Type
  [rows : Fintype W]
  [dec : DecidableEq W]
  [pos : Nonempty W]
  [cols : ∀ j, Fintype (E j)]
  mat : Matrix W (∀ j, E j) ℂ
  rank : Full mat

attribute [instance] Factor.rows Factor.dec Factor.pos Factor.cols

namespace Factor
variable {P : Data} (G : Factor P) {V : Type} [Fintype V] (A B : System P.X V)

abbrev data := P.tensor G.E G.mat G.rank
abbrev lift := P.liftTensor G.E G.mat G.rank A

def total := (Fintype.card G.W : ℝ) *
  P.eval.hubVolume P.positive P.nonneg (Placement.plane P.h) P.place (Raw.rows G.E G.mat)

theorem original :
    G.data.original (G.lift A) = Fintype.card G.W * P.original A + Fintype.card V * G.total := by
  unfold data lift Data.original
  rw [P.liftTensor_assignment]
  refine (P.eval.ppVolume_columns P.positive P.nonneg P.h P.place (tensorRows (P.assignment A) G.mat)
    (P.tensorAlphabet G.E G.mat G.rank A)).trans ?_
  exact P.eval.tensor_volume P.positive P.nonneg P.pair P.h P.place _ _ (P.assignment_full A) G.rank

theorem join :
    G.data.original ((G.lift A).join (G.lift B)) =
      Fintype.card G.W * P.original (A.join B) + Fintype.card V * G.total := by
  classical
  unfold data lift
  rw [Data.original_join,Data.original_join,P.liftTensor_assignment,P.liftTensor_assignment]
  refine (P.eval.ppVolume_join_columns P.positive P.nonneg P.h P.place
    (tensorRows (P.assignment A) G.mat) (tensorRows (P.assignment B) G.mat)
    (P.tensorAlphabet G.E G.mat G.rank A) (P.tensorAlphabet G.E G.mat G.rank B)).trans ?_
  rw [P.eval.ppVolume_join_tensor]
  exact P.eval.tensor_volume P.positive P.nonneg P.pair P.h P.place _ _
    (((Full.pair _ _ (P.assignment_full A) (P.assignment_full B)).mix 1).equations) G.rank

theorem normalized_gain (s : ℝ) :
    G.data.original ((G.lift A).join (G.lift B)) / (s * Fintype.card G.W) -
      G.data.original (G.lift B) / (s * Fintype.card G.W) =
    P.original (A.join B) / s - P.original B / s := by
  have hn : (Fintype.card G.W : ℝ) ≠ 0 := by positivity
  rw [G.join,G.original,← sub_div,add_sub_add_right_eq_sub,← mul_sub,mul_comm s,
    mul_div_mul_left _ _ hn,sub_div]

end Factor
end
end ZilberPink.Spectrum.Presentation
