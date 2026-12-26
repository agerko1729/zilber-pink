import ZilberPink.Spectrum.Presentations.Flags

/-!
# Direct sums of systems

Disjoint sets of variables realize independent outputs. The
combined presentation adds their volumes and preserves bounded
inclusions. See §B2 of OpenAI, *Adelic comparison for tensors
and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
noncomputable section
section
variable {V Z : Type} [Fintype V] [Fintype Z]

namespace System
variable {γ : Type} [Fintype γ] {X : γ → Type} [∀ t, Fintype (X t)]
    (A : System X V) (B : System X Z)

def direct : System X (V ⊕ Z) where
  μ t := A.μ t ⊕ B.μ t
  I := A.I ⊕ B.I
  rows := (fromBlocks A.rows 0 0 B.rows).submatrix (Equiv.sumSumSumComm A.I B.I V Z)
    (splitRegister X A.μ B.μ)
  full := ((A.full.blocks B.full).submatrix (Equiv.sumSumSumComm A.I B.I V Z).injective).columns
    (splitRegister X A.μ B.μ)

theorem act_direct (x : Inputs X A.μ) (y : Inputs X B.μ) (w : V ⊕ Z → ℂ) :
    (A.direct B).act (both x y) w ↔ A.act x (w ∘ Sum.inl) ∧ B.act y (w ∘ Sum.inr) := by
  let U : Register X A.μ → ℂ := fun i => x i.1.1 i.1.2 i.2
  let T : Register X B.μ → ℂ := fun i => y i.1.1 i.1.2 i.2
  have he : (fun i => both x y i.1.1 i.1.2 i.2) ∘ (splitRegister X A.μ B.μ).symm = Sum.elim U T := by
    funext i
    rcases i with ⟨⟨_,_⟩,_⟩|⟨⟨_,_⟩,_⟩ <;> rfl
  unfold act direct
  rw [submatrix_mulVec_equiv,he,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
  constructor
  · intro h
    constructor
    · funext i
      cases i with
      | inl i => exact congrFun h (.inl (.inl i))
      | inr v => exact congrFun h (.inr (.inl v))
    funext i
    cases i with
    | inl j => exact congrFun h (.inl (.inr j))
    | inr z => exact congrFun h (.inr (.inr z))
  rintro ⟨ha,hb⟩
  funext i
  rcases i with (i|j)|(v|z)
  · exact congrFun ha (.inl i)
  · exact congrFun hb (.inl j)
  · exact congrFun ha (.inr v)
  exact congrFun hb (.inr z)

variable {A B} {A' : System X V} {B' : System X Z} {b : ℝ}

theorem Literal.direct (ha : A.Literal A' b) (hb : B.Literal B' b) (h : 0 ≤ b) :
    (A.direct B).Literal (A'.direct B') b := by
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨g,hg,eg⟩ := hb
  have hl := hf.collect (uniform_zero (μ:=B.μ) h)
  have hr := (uniform_zero (μ:=A.μ) h).collect hg
  simp only [add_zero] at hl
  simp only [zero_add] at hr
  refine ⟨_,hl.fork hr,fun x w hx => ?_⟩
  rw [← both_parts x,act_direct] at hx
  exact (A'.act_direct B' _ _ w).mpr ⟨ef _ _ hx.1,eg _ _ hx.2⟩

end System

theorem Data.volume_direct (P : Data) (A : System P.X V) (B : System P.X Z) (s : ℝ) :
    P.volume (A.direct B) s = P.volume A s + P.volume B s := by
  let R := fromBlocks A.rows 0 0 B.rows
  let e := Equiv.sumSumSumComm A.I B.I V Z
  let D := Alphabet P.D A.μ
  let E := Alphabet P.D B.μ
  let T := Presentation.pair D E (copies P.X P.D P.generator A.μ) (copies P.X P.D P.generator B.μ)
  have he : (R.submatrix e id)*T = Presentation.direct D E (P.assignment A) (P.assignment B) := by
    change (R*T).submatrix e id = _
    rw [show R*T = _ from pair_mul D E _ _ A.rows B.rows]
    rfl
  refine (P.eval.presented_copies P.positive P.nonneg P.h P.place s P.X P.D P.generator
    A.μ B.μ (R.submatrix e id)).trans ?_
  rw [he]
  exact P.eval.presented_direct P.positive P.nonneg P.pair P.h P.place s D E _ _
    (P.assignment_full A) (P.assignment_full B)

end

/-! ## Direct sums of volume classes -/

variable {α : Type*} {l : Filter α} {M : Scales l}
    {V Z : α → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (Z i)]
local notation "W" => fun i => V i ⊕ Z i

namespace Family

/-- The size bound counts variables only. To reuse the join bound
for different outputs, treat all rows as equations. -/
private def equationsOnly (A : Family M V) : Family M (fun _ => Empty) where
  sys i := {
    μ := (A.sys i).μ
    I := (A.sys i).I ⊕ V i
    rows := (A.sys i).rows.submatrix (Equiv.sumEmpty _ Empty) id
    full := (A.sys i).full.submatrix (Equiv.sumEmpty _ Empty).injective }
  size := A.size

variable (A A' : Family M V) (B B' : Family M Z)

def direct : Family M W where
  sys i := (A.sys i).direct (B.sys i)
  size := (A.equationsOnly.join B.equationsOnly).size

theorem value_direct : (A.direct B).value = A.value + B.value := by
  simp only [value_eq, ← map_add]
  apply congrArg
  funext i
  exact (congrArg (· / M.s i) ((M.P i).volume_direct (A.sys i) (B.sys i) _)).trans (add_div _ _ _)

variable {A A' B B'} in
theorem step.direct (ha : A.step A') (hb : B.step B') : (A.direct B).step (A'.direct B') :=
  (ha.and hb).mono fun _ h => h.1.direct h.2 zero_le_one

theorem gap_direct_right :
    (M.calculus W).gap (A.direct B) (A'.direct B) ≤ (M.calculus V).gap A A' := by
  refine (M.calculus V).gap_map (M.calculus W) (fun a => a.direct B)
    (fun ha => step.direct ha ((M.calculus Z).refl B)) ?_ A A'
  intro x y _
  change (y.direct B).value - (x.direct B).value ≤ y.value - x.value
  rw [value_direct, value_direct, add_sub_add_right_eq_sub]

theorem gap_direct_left :
    (M.calculus W).gap (A.direct B) (A.direct B') ≤ (M.calculus Z).gap B B' := by
  refine (M.calculus Z).gap_map (M.calculus W) (fun b => A.direct b)
    (fun hb => step.direct ((M.calculus V).refl A) hb) ?_ B B'
  intro x y _
  change (A.direct y).value - (A.direct x).value ≤ y.value - x.value
  rw [value_direct, value_direct, add_sub_add_left_eq_sub]

theorem gap_direct :
    (M.calculus W).gap (A.direct B) (A'.direct B') ≤
      (M.calculus V).gap A A' + (M.calculus Z).gap B B' :=
  ((M.calculus W).gap_triangle _ (A'.direct B) _).trans
    (add_le_add (A.gap_direct_right A' B) (A'.gap_direct_left B B'))

variable {A A' B B'} in
theorem le_direct (ha : (M.calculus V).le A A') (hb : (M.calculus Z).le B B') :
    (M.calculus W).le (A.direct B) (A'.direct B') := by
  have hh := A.gap_direct A' B B'
  rw [((M.calculus V).le_iff_gap _ _).mp ha, ((M.calculus Z).le_iff_gap _ _).mp hb, add_zero] at hh
  exact ((M.calculus W).le_iff_gap _ _).mpr (le_antisymm hh ((M.calculus W).gap_nonneg _ _))

end Family

namespace Scales
variable (M V Z)

def direct : (M.calculus V).Space → (M.calculus Z).Space → (M.calculus W).Space :=
  Quotient.lift₂ (fun A B => (M.calculus W).point (Family.direct A B))
    (fun _ _ _ _ h k => Quotient.sound ⟨Family.le_direct h.1 k.1, Family.le_direct h.2 k.2⟩)

@[simp] theorem direct_point (A : Family M V) (B : Family M Z) :
    M.direct V Z ((M.calculus V).point A) ((M.calculus Z).point B) =
      (M.calculus W).point (A.direct B) := rfl

theorem direct_mono {x y : (M.calculus V).Space} {p q : (M.calculus Z).Space}
    (hx : x ≤ y) (hp : p ≤ q) : M.direct V Z x p ≤ M.direct V Z y q := by
  obtain ⟨A,rfl⟩ := (M.calculus V).point_surjective x
  obtain ⟨A',rfl⟩ := (M.calculus V).point_surjective y
  obtain ⟨B,rfl⟩ := (M.calculus Z).point_surjective p
  obtain ⟨B',rfl⟩ := (M.calculus Z).point_surjective q
  exact Family.le_direct hx hp

theorem value_direct (x : (M.calculus V).Space) (y : (M.calculus Z).Space) :
    (M.calculus W).value (M.direct V Z x y) = (M.calculus V).value x + (M.calculus Z).value y :=
  Quotient.inductionOn₂ x y Family.value_direct

end Scales
end
end ZilberPink.Spectrum.Presentation
