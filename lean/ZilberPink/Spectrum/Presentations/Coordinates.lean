import ZilberPink.Spectrum.Presentations.Families
import ZilberPink.Spectrum.Presentations.Shifts

/-!
# Changing the output coordinates of a presentation

An invertible change on the output leaves the equations
and all scalar maps of variables in place. Its determinant
determines the volume shift. See §B2 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
noncomputable section
section
variable {V Z : Type} [Fintype V] [Fintype Z]

namespace System
variable {γ : Type} [Fintype γ] {X : γ → Type} [∀ t, Fintype (X t)]
    (A : System X V)

def relabel (e : Z ≃ V) : System X Z where
  μ := A.μ
  I := A.I
  rows := A.rows.submatrix ((Equiv.refl A.I).sumCongr e) id
  full := A.full.submatrix ((Equiv.refl A.I).sumCongr e).injective

theorem act_relabel (e : Z ≃ V) (u : Inputs X A.μ) (y : Z → ℂ) :
    (A.relabel e).act u y ↔ A.act u (y ∘ e.symm) := by
  constructor
  · intro h
    funext i
    cases i with
    | inl j => exact congrFun h (.inl j)
    | inr j =>
      obtain ⟨k,rfl⟩ := e.surjective j
      change _ = y (e.symm (e k))
      rw [e.symm_apply_apply]
      exact congrFun h (.inr k)
  intro h
  funext i
  cases i with
  | inl j => exact congrFun h (.inl j)
  | inr j =>
    exact (congrFun h (.inr (e j))).trans (congrArg y (e.symm_apply_apply j))

theorem Literal.relabel {A B : System X V} {b : ℝ} (h : A.Literal B b) (e : Z ≃ V) :
    (A.relabel e).Literal (B.relabel e) b := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun x y hx => (B.act_relabel e _ y).mpr (he x _ ((A.act_relabel e x y).mp hx))⟩

theorem relabel_symm (e : Z ≃ V) : (A.relabel e).relabel e.symm = A := by
  cases A
  unfold relabel
  congr 1
  ext (i|j) k <;> simp

theorem relabel_scale (e : Z ≃ V) (a : ℝ) :
    (A.relabel e).scale a = (A.scale a).relabel e := by
  classical
  unfold relabel scale
  congr 1
  ext (i|j) k <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,one_apply,ite_mul,mul_ite]

variable [DecidableEq V]

open Classical in
def change (g : Matrix V V ℂ) (hg : g.det ≠ 0) : System X V where
  μ := A.μ
  I := A.I
  rows := fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 g * A.rows
  full := A.full.basis _ _ _ (by simp) hg

theorem act_change (g : Matrix V V ℂ) (hg : g.det ≠ 0) (u : Inputs X A.μ) (y : V → ℂ) :
    (A.change g hg).act u (g.mulVec y) ↔ A.act u y := by
  classical
  let G := fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 g
  have hG : IsUnit G := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (by simpa [G,det_fromBlocks_zero₁₂] using hg))
  have he : G.mulVec (Sum.elim 0 y) = Sum.elim (0 : A.I → ℂ) (g.mulVec y) := by
    simp [G,fromBlocks_mulVec]
  let x := fun i : Register X A.μ => u i.1.1 i.1.2 i.2
  change (G * A.rows).mulVec x = Sum.elim (0 : A.I → ℂ) (g.mulVec y) ↔ _
  rw [← mulVec_mulVec,← he,(mulVec_injective_of_isUnit hG).eq_iff]
  rfl

theorem Literal.change {A B : System X V} {b : ℝ} (h : A.Literal B b)
    (g : Matrix V V ℂ) (hg : g.det ≠ 0) :
    (A.change g hg).Literal (B.change g hg) b := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,fun x y hx => ?_⟩
  obtain ⟨z,rfl⟩ := (mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hg))) y
  exact (B.act_change g hg _ z).mpr (he x z ((A.act_change g hg x z).mp hx))

theorem change_inv (g : Matrix V V ℂ) (hg : g.det ≠ 0) (hi : g⁻¹.det ≠ 0) :
    (A.change g hg).change g⁻¹ hi = A := by
  classical
  let G (x : Matrix V V ℂ) := fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 x
  have he : G g⁻¹ * (G g * A.rows) = A.rows := by
    rw [← Matrix.mul_assoc]
    simp [G,fromBlocks_multiply,fromBlocks_one,nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg)]
  cases A
  unfold change
  congr 1

theorem change_scale (g : Matrix V V ℂ) (hg : g.det ≠ 0) (a : ℝ) :
    (A.change g hg).scale a = (A.scale a).change g hg := by
  classical
  letI := Classical.decEq V
  let G (x : Matrix V V ℂ) := fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 x
  let s := (Real.exp a : ℂ) • (1 : Matrix V V ℂ)
  unfold change scale
  congr 1
  change G s * (G g * A.rows) = G g * (G s * A.rows)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp [G,s,fromBlocks_multiply]

end System

namespace Data
variable (P : Data) (A : System P.X V) (s : ℝ)

theorem volume_relabel (e : Z ≃ V) : P.volume (A.relabel e) s = P.volume A s := by
  change P.eval.presented _ _ _ _ s _ ((P.assignment A).submatrix ((Equiv.refl A.I).sumCongr e) id) = _
  unfold Adelic.Evaluation.presented
  rw [P.eval.rowTotal_submatrix]
  rfl

theorem volume_change [DecidableEq V] (g : Matrix V V ℂ) (hg : g.det ≠ 0) :
    P.volume (A.change g hg) s = P.volume A s + P.τ * Real.log ‖g.det‖ := by
  classical
  let G := fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 g
  change P.eval.presented _ _ _ _ s _ (G * A.rows * copies P.X P.D P.generator A.μ) = _
  rw [Matrix.mul_assoc]
  exact P.eval.presented_basis P.positive P.nonneg P.pair P.h P.place s _ _
    (P.assignment_full A) 1 0 g (by simp) hg

open private Adelic.Evaluation.ppVolume_correction from ZilberPink.Spectrum.Presentations.Gap in
theorem correction_eq (B : System P.X Z) (hi : Fintype.card A.I = Fintype.card B.I)
    (hv : Fintype.card V = Fintype.card Z) :
    P.original A - P.volume A s = P.original B - P.volume B s := by
  unfold original volume
  rw [Adelic.Evaluation.ppVolume_correction P.eval _ _ _ _ s _ (P.assignment A),
    Adelic.Evaluation.ppVolume_correction P.eval _ _ _ _ s _ (P.assignment B),hi,hv]
  ring

theorem original_relabel (e : Z ≃ V) : P.original (A.relabel e) = P.original A := by
  have h := P.correction_eq (A.relabel e) 1 A rfl (Fintype.card_congr e)
  rw [volume_relabel] at h
  linarith only [h]

theorem original_change [DecidableEq V] (g : Matrix V V ℂ) (hg : g.det ≠ 0) :
    P.original (A.change g hg) = P.original A + P.τ * Real.log ‖g.det‖ := by
  have h := P.correction_eq (A.change g hg) 1 A rfl rfl
  rw [volume_change] at h
  linarith only [h]

end Data
end

/-! ## Families

There is no growth condition on the entries of the change of
basis. The same determinant term occurs on both sides of a
comparison and cancels in the ordered group. -/

namespace Family
open Filter
variable {α : Type*} {l : Filter α} {M : Scales l}
    {V Z : α → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (Z i)]
    (A B : Family M V) (e : ∀ i, Z i ≃ V i)
local notation "C" => Scales.calculus M V
local notation "D" => Scales.calculus M Z

def relabel : Family M Z := ⟨fun i => (A.sys i).relabel (e i),A.size⟩

theorem value_relabel : (A.relabel e).value = A.value := by
  unfold value
  apply congrArg
  funext i
  exact congrArg (· / M.s i) ((M.P i).original_relabel (A.sys i) (e i))

theorem relabel_symm : (A.relabel e).relabel (fun i => (e i).symm) = A :=
  Family.ext _ _ (funext fun i => (A.sys i).relabel_symm (e i))

theorem relabel_shift (a : ℝ) : (A.relabel e).shift a = (A.shift a).relabel e :=
  Family.ext _ _ (funext fun i => (A.sys i).relabel_scale (e i) _)

private theorem step_relabel {A B : Family M V} (h : A.step B) :
    (A.relabel e).step (B.relabel e) := h.mono fun i hi => hi.relabel (e i)

private theorem cost_relabel {A B : Family M V} (_h : A.step B) :
    (B.relabel e).value - (A.relabel e).value ≤ B.value - A.value := by
  rw [value_relabel,value_relabel]

private theorem gap_relabel_le : (D).gap (A.relabel e) (B.relabel e) ≤ (C).gap A B :=
  (C).gap_map (D) (fun X => X.relabel e) (step_relabel e) (cost_relabel e) A B

theorem gap_relabel : (D).gap (A.relabel e) (B.relabel e) = (C).gap A B := by
  refine le_antisymm (gap_relabel_le A B e) ?_
  simpa only [relabel_symm] using gap_relabel_le (A.relabel e) (B.relabel e) (fun i => (e i).symm)

theorem gap_shift_relabel (a b : ℝ) :
    (D).gap ((A.relabel e).shift a) ((B.relabel e).shift b) =
      (C).gap (A.shift a) (B.shift b) := by
  rw [relabel_shift,relabel_shift,gap_relabel]

theorem le_relabel {A B : Family M V} (h : (C).le A B) : (D).le (A.relabel e) (B.relabel e) :=
  (C).le_map (D) (fun X => X.relabel e) (step_relabel e) (cost_relabel e) h

def relabelMap : (C).Space →o (D).Space := (C).lift (D) (fun X => X.relabel e) (le_relabel e)

@[simp] theorem relabelMap_point : relabelMap e ((C).point A) = (D).point (A.relabel e) := rfl

variable [∀ i, DecidableEq (V i)]
    (g : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0)

def change : Family M V := ⟨fun i => (A.sys i).change (g i) (hg i),A.size⟩

theorem value_change : (A.change g hg).value =
    A.value + Asymptotic.mk l (fun i => (M.P i).τ * Real.log ‖(g i).det‖ / M.s i) := by
  unfold value
  rw [← map_add]
  apply congrArg
  funext i
  simp only [Pi.add_apply,original,change,Data.original_change,add_div]

theorem change_inv (hi : ∀ i, (g i)⁻¹.det ≠ 0) :
    (A.change g hg).change (fun i => (g i)⁻¹) hi = A :=
  Family.ext _ _ (funext fun i => (A.sys i).change_inv (g i) (hg i) (hi i))

theorem change_shift (a : ℝ) : (A.change g hg).shift a = (A.shift a).change g hg :=
  Family.ext _ _ (funext fun i => (A.sys i).change_scale (g i) (hg i) _)

private theorem step_change {A B : Family M V} (h : A.step B) :
    (A.change g hg).step (B.change g hg) := h.mono fun i hi => hi.change (g i) (hg i)

private theorem cost_change {A B : Family M V} (_h : A.step B) :
    (B.change g hg).value - (A.change g hg).value ≤ B.value - A.value := by
  rw [value_change,value_change,add_sub_add_right_eq_sub]

private theorem gap_change_le : (C).gap (A.change g hg) (B.change g hg) ≤ (C).gap A B :=
  (C).gap_map (C) (fun X => X.change g hg) (step_change g hg) (cost_change g hg) A B

theorem gap_change : (C).gap (A.change g hg) (B.change g hg) = (C).gap A B := by
  refine le_antisymm (gap_change_le A B g hg) ?_
  have hi (i) : (g i)⁻¹.det ≠ 0 := by simp [Matrix.det_nonsing_inv,hg]
  simpa only [change_inv] using gap_change_le (A.change g hg) (B.change g hg) (fun i => (g i)⁻¹) hi

theorem gap_shift_change (a b : ℝ) :
    (C).gap ((A.change g hg).shift a) ((B.change g hg).shift b) =
      (C).gap (A.shift a) (B.shift b) := by
  rw [change_shift,change_shift,gap_change]

theorem le_change {A B : Family M V} (h : (C).le A B) :
    (C).le (A.change g hg) (B.change g hg) :=
  (C).le_map (C) (fun X => X.change g hg) (step_change g hg) (cost_change g hg) h

def changeMap : (C).Space →o (C).Space :=
  (C).lift (C) (fun X => X.change g hg) (le_change g hg)

@[simp] theorem changeMap_point : changeMap g hg ((C).point A) = (C).point (A.change g hg) := rfl

end Family
end
end ZilberPink.Spectrum.Presentation
