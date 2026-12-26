import ZilberPink.Spectrum.Presentations.Families
import ZilberPink.Spectrum.Presentations.Shifts

/-!
# A split flag on the output

Project to the first summand or impose its vanishing and retain
the second. The same bounded map of variables then works for
each part. Their corrected volumes add at every reference size.
See §B2 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
noncomputable section
section
variable {V Z : Type} [Fintype V] [Fintype Z]

namespace System
variable {γ : Type} [Fintype γ] {X : γ → Type} [∀ t, Fintype (X t)]
    (A : System X (V ⊕ Z))

def first : System X V where
  μ := A.μ
  I := A.I
  rows := flagFirst A.rows
  full := A.full.flagFirst

def last : System X Z where
  μ := A.μ
  I := A.I ⊕ V
  rows := flagLast A.rows
  full := A.full.flagLast

theorem act_first (x : Inputs X A.μ) (y : V → ℂ) :
    A.first.act x y ↔ ∃ z, A.act x (Sum.elim y z) := by
  constructor
  · intro h
    let z i := A.rows.mulVec (fun j => x j.1.1 j.1.2 j.2) (.inr (.inr i))
    refine ⟨z,?_⟩
    funext i
    rcases i with i | (v | w)
    · exact congrFun h (.inl i)
    · exact congrFun h (.inr v)
    rfl
  rintro ⟨z,h⟩
  funext i
  cases i with
  | inl i => exact congrFun h (.inl i)
  | inr v => exact congrFun h (.inr (.inl v))

theorem act_last (x : Inputs X A.μ) (z : Z → ℂ) :
    A.last.act x z ↔ A.act x (Sum.elim 0 z) := by
  constructor
  · intro h
    funext i
    rcases i with i | (v | w)
    · exact congrFun h (.inl (.inl i))
    · exact congrFun h (.inl (.inr v))
    exact congrFun h (.inr w)
  intro h
  funext i
  rcases i with (i | v) | w
  · exact congrFun h (.inl i)
  · exact congrFun h (.inr (.inl v))
  exact congrFun h (.inr (.inr w))

variable {A} {B : System X (V ⊕ Z)} {b : ℝ}

theorem Literal.first (h : A.Literal B b) : A.first.Literal B.first b := by
  obtain ⟨f,hf,ha⟩ := h
  refine ⟨f,hf,fun x y hx => ?_⟩
  obtain ⟨z,hz⟩ := (A.act_first x y).mp hx
  exact (B.act_first (f x) y).mpr ⟨z,ha x _ hz⟩

theorem Literal.last (h : A.Literal B b) : A.last.Literal B.last b := by
  obtain ⟨f,hf,ha⟩ := h
  exact ⟨f,hf,fun x z hx => (B.act_last (f x) z).mpr (ha x _ ((A.act_last x z).mp hx))⟩

end System

theorem Data.volume_flag (P : Data) (A : System P.X (V ⊕ Z)) (s : ℝ) :
    P.volume A s = P.volume A.first s + P.volume A.last s :=
  P.eval.presented_flag P.positive P.nonneg P.h P.place s (Alphabet P.D A.μ) (P.assignment A)

end

/-! ## Projection and conditioning on volume classes -/

variable {α : Type*} {l : Filter α} {M : Scales l}
    {V Z : α → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (Z i)]
local notation "W" => fun i => V i ⊕ Z i

namespace Family
variable (A B : Family M (fun i => V i ⊕ Z i))

def first : Family M V := ⟨fun i => (A.sys i).first,A.size⟩
def last : Family M Z := ⟨fun i => (A.sys i).last,A.size⟩

theorem value_flag : A.value = A.first.value + A.last.value := by
  simp only [value_eq, ← map_add]
  apply congrArg
  funext i
  exact (congrArg (· / M.s i) ((M.P i).volume_flag (A.sys i) _)).trans (add_div _ _ _)

variable {A B}

theorem step.first (h : A.step B) : A.first.step B.first := h.mono fun _ hi => hi.first
theorem step.last (h : A.step B) : A.last.step B.last := h.mono fun _ hi => hi.last

private theorem first_diff (h : A.step B) : B.first.value - A.first.value ≤ B.value - A.value := by
  rw [A.value_flag, B.value_flag, add_sub_add_comm]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (mono _ _ h.last))

private theorem last_diff (h : A.step B) : B.last.value - A.last.value ≤ B.value - A.value := by
  rw [A.value_flag, B.value_flag, add_sub_add_comm]
  exact le_add_of_nonneg_left (sub_nonneg.mpr (mono _ _ h.first))

variable (A B)

theorem gap_first : (M.calculus V).gap A.first B.first ≤ (M.calculus W).gap A B :=
  (M.calculus W).gap_map (M.calculus V) first step.first first_diff A B

theorem gap_last : (M.calculus Z).gap A.last B.last ≤ (M.calculus W).gap A B :=
  (M.calculus W).gap_map (M.calculus Z) last step.last last_diff A B

end Family

namespace Scales
variable (M V Z)

def first : (M.calculus W).Space →o (M.calculus V).Space :=
  (M.calculus W).lift (M.calculus V) Family.first
    ((M.calculus W).le_map (M.calculus V) Family.first Family.step.first Family.first_diff)

def last : (M.calculus W).Space →o (M.calculus Z).Space :=
  (M.calculus W).lift (M.calculus Z) Family.last
    ((M.calculus W).le_map (M.calculus Z) Family.last Family.step.last Family.last_diff)

@[simp] theorem first_point (A : Family M W) :
    M.first V Z ((M.calculus W).point A) = (M.calculus V).point A.first := rfl

@[simp] theorem last_point (A : Family M W) :
    M.last V Z ((M.calculus W).point A) = (M.calculus Z).point A.last := rfl

theorem value_flag (p : (M.calculus W).Space) :
    (M.calculus W).value p = (M.calculus V).value (M.first V Z p) + (M.calculus Z).value (M.last V Z p) := by
  obtain ⟨A,rfl⟩ := (M.calculus W).point_surjective p
  exact A.value_flag

end Scales
end
end ZilberPink.Spectrum.Presentation
