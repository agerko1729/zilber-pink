import ZilberPink.Spectrum.Origin.GramVolume
import ZilberPink.Spectrum.Origin.SingularValues
import ZilberPink.Spectrum.Presentations.Coordinates
import ZilberPink.Spectrum.Presentations.Expansion

/-!
# Gram matrices of joined outputs

Independent variables carry disjoint synchronized cloud tags.
Their output Gram matrices therefore add. These are the output
rows before imposing the equations. See the row action in §B3
of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Matrix
noncomputable section

namespace Raw
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (A : Matrix V (∀ j, D j) ℂ) (B : Matrix V (∀ j, E j) ℂ)

open private contract_tags from ZilberPink.Spectrum.Presentations.Gap in
theorem tagRows_gram :
    tagRows D E A B * (tagRows D E A B)ᴴ = A * Aᴴ + B * Bᴴ := by
  ext i j
  have h := contract_tags D E A B i (fun x => Star.star (tagRows D E A B j x))
  simpa only [Matrix.mul_apply,Matrix.add_apply,conjTranspose_apply,tagRows_inl,tagRows_inr,mul_comm] using h

end Raw

namespace Presentation.Data
variable (P : Data) {V : Type} [Fintype V] (A B : System P.X V)

def output := (P.assignment A).submatrix Sum.inr id

def gram := P.output A * (P.output A)ᴴ

private theorem output_join :
    P.output (A.join B) =
      (Raw.tagRows (Alphabet P.D A.μ) (Alphabet P.D B.μ) (P.output A) (P.output B)).submatrix id
        (Equiv.piCongrRight (splitAlphabet P.D A.μ B.μ)) := by
  let D := Alphabet P.D A.μ
  let E := Alphabet P.D B.μ
  let e := splitRegister P.X A.μ B.μ
  let f := Equiv.piCongrRight (splitAlphabet P.D A.μ B.μ)
  let R := joinRows 1 (fromBlocks A.rows 0 0 B.rows)
  let C := Presentation.pair D E (copies P.X P.D P.generator A.μ) (copies P.X P.D P.generator B.μ)
  have he : copies P.X P.D P.generator (fun t => A.μ t ⊕ B.μ t) = C.submatrix e f := by
    ext i x
    exact copies_pair P.X P.D P.generator A.μ B.μ i x
  change (R.submatrix id e * copies P.X P.D P.generator (fun t => A.μ t ⊕ B.μ t)).submatrix Sum.inr id = _
  rw [he,submatrix_mul_equiv]
  unfold R C
  rw [← join_mul,pair_mul,joinRows_eq,leftPart,one_smul]
  rfl

theorem gram_join : P.gram (A.join B) = P.gram A + P.gram B := by
  let M := Raw.tagRows (Alphabet P.D A.μ) (Alphabet P.D B.μ) (P.output A) (P.output B)
  let e := Equiv.piCongrRight (splitAlphabet P.D A.μ B.μ)
  unfold gram
  rw [output_join]
  change M.submatrix id e * (M.submatrix id e)ᴴ = _
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  exact Raw.tagRows_gram _ _ _ _

private theorem lower_block {I J : Type} [Fintype I] [DecidableEq I]
    (g : Matrix V V ℂ) (T : Matrix (I ⊕ V) J ℂ) :
    (fromBlocks (1 : Matrix I I ℂ) 0 0 g * T).submatrix Sum.inr id =
      g * T.submatrix Sum.inr id := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type]

theorem output_change [DecidableEq V] (g : Matrix V V ℂ) (hg : g.det ≠ 0) :
    P.output (A.change g hg) = g * P.output A := by
  classical
  change (fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 g * A.rows * copies P.X P.D P.generator A.μ).submatrix
    Sum.inr id = _
  rw [Matrix.mul_assoc,lower_block]
  rfl

theorem gram_change [DecidableEq V] (g : Matrix V V ℂ) (hg : g.det ≠ 0) :
    P.gram (A.change g hg) = g * P.gram A * gᴴ := by
  unfold gram
  rw [output_change]
  change (g * P.output A) * (g * P.output A)ᴴ = _
  simp only [conjTranspose_mul,Matrix.mul_assoc]

theorem output_scale (a : ℝ) :
    P.output (A.scale a) = (Real.exp a : ℂ) • P.output A := by
  classical
  change (fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 ((Real.exp a : ℂ) • (1 : Matrix V V ℂ)) *
    A.rows * copies P.X P.D P.generator A.μ).submatrix Sum.inr id = _
  rw [Matrix.mul_assoc,lower_block,Matrix.smul_mul,Matrix.one_mul]
  rfl

theorem gram_scale (a : ℝ) : P.gram (A.scale a) = (Real.exp (2*a) : ℂ) • P.gram A := by
  unfold gram
  rw [output_scale]
  change ((Real.exp a : ℂ) • P.output A) * ((Real.exp a : ℂ) • P.output A)ᴴ = _
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,two_mul,Real.exp_add]
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]

end Presentation.Data
end
end ZilberPink.Spectrum

/-!
## The origin from one variable

Take the output of a single variable with no equations. Its
cloud alphabets and Gram matrix are those of its generator.
In particular an identity wire at zero height realizes the
origin even if the catalogue contains other generators with
nontrivial factors elsewhere. See §B3 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix Filter
noncomputable section

private def tag {γ : Type} (X : γ → Type) (t : γ) : X t ≃ Register X (Formula.leaf t).μ :=
  Equiv.ofBijective (fun x => ⟨Formula.first t,x⟩) ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj h).2,by
    rintro ⟨i,x⟩
    cases Formula.eq_first t i
    exact ⟨x,rfl⟩⟩

namespace Data
variable (P : Data) (t : P.γ)

open Classical in
def wire : System P.X (P.X t) where
  I := Empty
  μ := (Formula.leaf t).μ
  rows := (1 : Matrix (P.X t) (P.X t) ℂ).submatrix (Equiv.emptySum Empty _) (tag P.X t).symm
  full := by
    have h : Full (1 : Matrix (P.X t) (P.X t) ℂ) := by simp [Full]
    exact (h.columns (tag P.X t).symm).submatrix (Equiv.emptySum Empty _).injective

instance : IsEmpty (P.wire t).I := inferInstanceAs (IsEmpty Empty)

@[simp] theorem count_wire : P.count (P.wire t) = 1 := by
  change Fintype.card (Sigma (Formula.leaf t).μ) = 1
  exact Fintype.card_eq_one_iff.mpr ⟨Formula.first t,Formula.eq_first t⟩

@[simp] theorem dimension_wire : P.dimension (P.wire t) = Fintype.card (P.X t) :=
  Fintype.card_congr (tag P.X t).symm

@[simp] theorem alphabet_wire (j : P.κ) :
    Fintype.card (Alphabet P.D (P.wire t).μ j) = Fintype.card (P.D t j) :=
  Fintype.card_congr (tag (fun i => P.D i j) t).symm

private def columns : (∀ j, P.D t j) ≃ (∀ j, Alphabet P.D (P.wire t).μ j) :=
  Equiv.piCongrRight (fun j => tag (fun i => P.D i j) t)

private theorem output_wire : (P.output (P.wire t)).submatrix id (P.columns t) = P.generator t := by
  classical
  ext i x
  let u := tag P.X t
  let C := copies P.X P.D P.generator (Formula.leaf t).μ
  have hc (r) : C (u r) (P.columns t x) = P.generator t r x :=
    stackRows_at (fun a : Sigma (Formula.leaf t).μ => P.X a.1) (fun a => P.D a.1)
      (fun a => P.generator a.1) (Formula.first t) r x
  change (∑ r, (1 : Matrix (P.X t) (P.X t) ℂ) i (u.symm r) * C r (P.columns t x)) = _
  rw [← u.sum_comp]
  simp [hc,one_apply,ite_mul]

theorem gram_wire : P.gram (P.wire t) = P.generator t * (P.generator t)ᴴ := by
  rw [← P.output_wire,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  rfl

theorem gram_wire_one [DecidableEq (P.X t)] (e : (∀ j, P.D t j) ≃ P.X t)
    (he : P.generator t = (1 : Matrix (P.X t) (P.X t) ℂ).submatrix id e) :
    P.gram (P.wire t) = 1 := by
  rw [gram_wire,he,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id,conjTranspose_one,one_mul]

end Data

namespace Scales
variable {α : Type*} {l : Filter α} (M : Scales l) (t : ∀ i, (M.P i).γ)
    {R : ℝ} (hR : 0 < R) (hs : ∀ i, M.s i = Fintype.card ((M.P i).X (t i)) * R)

def wire : Family M (fun i => (M.P i).X (t i)) where
  sys i := (M.P i).wire (t i)
  size := by
    refine ⟨R⁻¹,0,Eventually.of_forall fun i => ?_⟩
    rw [Data.count_wire,Data.dimension_wire,hs,inv_mul_eq_div,mul_div_cancel_right₀ _ hR.ne']
    simp

@[simp] theorem wire_sys (i : α) : (M.wire t hR hs).sys i = (M.P i).wire (t i) := rfl

instance (i : α) : IsEmpty ((M.wire t hR hs).sys i).I := inferInstanceAs (IsEmpty Empty)

end Scales

end
end ZilberPink.Spectrum.Presentation

/-!
## Reading the displacement of an origin wire

Only factors at height zero may carry letters of the wire.
Even the other factors acquire a binary tag when we take a
join of two copies. We charge for moving these tags to zero.
See §B3 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Matrix Origin
noncomputable section
variable (P : Data) {V : Type} [Fintype V] [DecidableEq V] (A : System P.X V)

structure Neutral : Prop where
  empty : IsEmpty A.I
  unit : P.gram A = 1
  sites : ∀ j, P.h j = 0 ∨ Fintype.card (Alphabet P.D A.μ j) = 1

theorem neutral_wire (i : P.γ) [DecidableEq (P.X i)]
    (ho : P.generator i * (P.generator i)ᴴ = 1)
    (hs : ∀ j, P.h j = 0 ∨ Fintype.card (P.D i j) = 1) : P.Neutral (P.wire i) where
  empty := inferInstanceAs (IsEmpty Empty)
  unit := (P.gram_wire i).trans ho
  sites j := by rw [P.alphabet_wire]; exact hs j

local notation "d" => (Fintype.card V : ℝ)

theorem origin_error [IsEmpty A.I] :
    |P.original A - P.τ/2*Real.log ‖(P.gram A).det‖| ≤
      d * ∑ j, |P.h j| * Real.log (Fintype.card (Alphabet P.D A.μ j)) := by
  let D := Alphabet P.D A.μ
  have hf : Full (P.output A) := (P.assignment_full A).submatrix Sum.inr_injective
  have he := P.eval.hubVolume_rows_move P.positive P.nonneg P.pair D P.place (P.output A)
    P.h (fun _ => 0) hf
  have hv := P.eval.origin_volume P.positive P.nonneg P.pair D P.place (P.output A) hf
  unfold original
  rw [P.eval.ppVolume_no_equations]
  change |d * _ - _ * Real.log ‖(P.output A*(P.output A)ᴴ).det‖| ≤ _
  rw [← hv,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [sub_zero] at he
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

variable {P A} (H : P.Neutral A)

include H in
theorem Neutral.original : P.original A = 0 := by
  haveI := H.empty
  have he := P.origin_error A
  have hs (j) : |P.h j| * Real.log (Fintype.card (Alphabet P.D A.μ j)) = 0 := by
    rcases H.sites j with h|h <;> simp [h]
  simp only [hs] at he
  simpa [H.unit] using he

variable (g : Matrix V V ℂ) (hg : g.det ≠ 0) (R t : ℝ)
local notation "B" => System.scale (A.change g hg) (R*(-t)/P.τ)
local notation "J" => A.join B

include H in
theorem Neutral.join_error :
    |P.original J - P.τ/2*Real.log ‖(shiftGram g (P.τ/R) t).det‖| ≤
      d * ((∑ j, |P.h j|) * Real.log 2) := by
  haveI := H.empty
  haveI : IsEmpty (J).I := inferInstanceAs (IsEmpty (A.I ⊕ A.I))
  have hf : P.gram J = shiftGram g (P.τ/R) t := by
    rw [P.gram_join,P.gram_scale,P.gram_change,H.unit,Matrix.mul_one,shiftGram,
      show (-2*t) / (P.τ/R) = 2*(R*(-t)/P.τ) by rw [div_div_eq_mul_div]; ring]
  rw [← hf]
  refine (P.origin_error J).trans_eq ?_
  rw [Finset.sum_mul]
  refine congrArg (d * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rcases H.sites j with h|h
  · rw [h,abs_zero,zero_mul,zero_mul]
  change |P.h j| * Real.log (Fintype.card (Alphabet P.D (fun a => A.μ a ⊕ A.μ a) j)) = _
  rw [Fintype.card_congr (splitAlphabet P.D A.μ A.μ j),Fintype.card_sum,h]
  norm_num

include H in
theorem Neutral.call_error [Nonempty V] (hR : 0 < R) :
    |(P.original J - P.original A) / (d * R) - (singularLaw g (P.τ/R)).test false t| ≤
      ((∑ j, |P.h j|) + P.τ/2) * Real.log 2 / R := by
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let z := P.τ/R/(2*d)*Real.log ‖(shiftGram g (P.τ/R) t).det‖
  have hb := gram_call g (P.τ/R) t hg (div_pos P.positive hR)
  have he := H.join_error g hg R t
  have h₁ : |P.original J/(d*R)-z| ≤ ((∑ j, |P.h j|)*Real.log 2)/R := by
    rw [show z = (P.τ/2*Real.log ‖(shiftGram g (P.τ/R) t).det‖) / (d*R) by dsimp [z]; ring,
      ← sub_div,abs_div,abs_of_pos (mul_pos hd hR)]
    refine (div_le_div_of_nonneg_right he (mul_pos hd hR).le).trans_eq ?_
    rw [mul_div_mul_left _ _ hd.ne']
  have h₂ : |z-(singularLaw g (P.τ/R)).test false t| ≤ P.τ/R/2*Real.log 2 := by
    rw [abs_of_nonneg hb.1]
    exact hb.2
  rw [H.original,sub_zero]
  exact ((abs_sub_le _ z _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end
end ZilberPink.Spectrum.Presentation.Data
