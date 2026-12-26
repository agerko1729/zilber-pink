import ZilberPink.Spectrum.Presentations.Variables

/-!
# Systems of linear equations on typed variables

The output of the join is the sum of the independent
outputs. The meet imposes their equality and retains the
first output. See §B2 of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
noncomputable section

structure System {γ : Type} [Fintype γ] (X : γ → Type) [∀ t, Fintype (X t)] (V : Type) [Fintype V] where
  μ : γ → Type
  [finiteμ : ∀ t, Fintype (μ t)]
  I : Type
  [finiteI : Fintype I]
  rows : Matrix (I ⊕ V) (Register X μ) ℂ
  full : Full rows

attribute [instance] System.finiteμ System.finiteI

namespace System
variable {γ : Type} [Fintype γ] {X : γ → Type} [∀ t, Fintype (X t)] {V : Type} [Fintype V]
    (A B : System X V)

def join : System X V where
  μ t := A.μ t ⊕ B.μ t
  I := A.I ⊕ B.I
  rows := (joinRows 1 (fromBlocks A.rows 0 0 B.rows)).submatrix id (splitRegister X A.μ B.μ)
  full := by
    classical
    exact ((A.full.blocks B.full).mix 1).equations.columns (splitRegister X A.μ B.μ)

def meet : System X V where
  μ t := A.μ t ⊕ B.μ t
  I := (A.I ⊕ B.I) ⊕ V
  rows := (mix (-1) (fromBlocks A.rows 0 0 B.rows)).submatrix id (splitRegister X A.μ B.μ)
  full := by
    classical
    exact ((A.full.blocks B.full).mix (-1)).columns (splitRegister X A.μ B.μ)

open Classical in
def scale (a : ℝ) : System X V where
  μ := A.μ
  I := A.I
  rows := fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 ((Real.exp a : ℂ) • (1 : Matrix V V ℂ)) * A.rows
  full := A.full.basis _ _ _ (by simp) (by simp)

@[simp] theorem scale_zero : A.scale 0 = A := by
  simp [scale,fromBlocks_one]

theorem scale_add (a b : ℝ) : (A.scale b).scale a = A.scale (a+b) := by
  classical
  let G (x : ℝ) := fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 ((Real.exp x : ℂ) • (1 : Matrix V V ℂ))
  unfold scale
  congr 1
  change G a * (G b * A.rows) = G (a+b) * A.rows
  rw [← Matrix.mul_assoc]
  simp [G,fromBlocks_multiply,Complex.exp_add,smul_smul,mul_comm]

def act (z : ∀ t, A.μ t → X t → ℂ) (y : V → ℂ) : Prop :=
  A.rows.mulVec (fun i => z i.1.1 i.1.2 i.2) = Sum.elim (0 : A.I → ℂ) y

variable (u : ∀ t, A.μ t → X t → ℂ) (v : ∀ t, B.μ t → X t → ℂ) (y : V → ℂ)

private def values := A.rows.mulVec (fun i => u i.1.1 i.1.2 i.2)

private theorem act_iff :
    A.act u y ↔ A.values u ∘ Sum.inl = 0 ∧ A.values u ∘ Sum.inr = y := by
  simp [act,values,funext_iff,Sum.forall]

private theorem mixed (z : ℂ) :
    ((mix z (fromBlocks A.rows 0 0 B.rows)).submatrix id (splitRegister X A.μ B.μ)).mulVec
        (fun i => Sum.elim (u i.1.1) (v i.1.1) i.1.2 i.2) =
      Sum.elim (Sum.elim (Sum.elim (A.values u ∘ Sum.inl) (B.values v ∘ Sum.inl))
        (z • (A.values u ∘ Sum.inr) + (B.values v ∘ Sum.inr))) (A.values u ∘ Sum.inr) := by
  let e := splitRegister X A.μ B.μ
  let U := fun i : Register X A.μ => u i.1.1 i.1.2 i.2
  let W := fun i : Register X B.μ => v i.1.1 i.1.2 i.2
  let T := fromBlocks A.rows 0 0 B.rows
  have he : (fun i => Sum.elim (u i.1.1) (v i.1.1) i.1.2 i.2) ∘ e.symm = Sum.elim U W := by
    funext i
    rcases i with ⟨⟨_,_⟩,_⟩|⟨⟨_,_⟩,_⟩ <;> rfl
  rw [submatrix_mulVec_equiv,he,Function.comp_id]
  let C : Matrix (Register X A.μ ⊕ Register X B.μ) Unit ℂ := fun i _ => Sum.elim U W i
  have hc : T*C = fun i _ => Sum.elim (A.values u) (B.values v) i := by
    have h : T.mulVec (Sum.elim U W) = Sum.elim (A.values u) (B.values v) := by
      unfold T
      rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
      rfl
    exact funext fun i => funext fun _ => congrFun h i
  funext i
  change (mix z T * C) i () = _
  rw [← mix_mul,hc]
  rcases i with (((i|j)|t)|w) <;> rfl

private theorem elim_zero {I J : Type} (f : I → ℂ) (g : J → ℂ) :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by simp [funext_iff,Sum.forall]

theorem act_join :
    (A.join B).act (fun t => Sum.elim (u t) (v t)) y ↔
      ∃ y₁ y₂, A.act u y₁ ∧ B.act v y₂ ∧ y₁+y₂ = y := by
  have he : (A.join B).values (fun t => Sum.elim (u t) (v t)) =
      Sum.elim (Sum.elim (A.values u ∘ Sum.inl) (B.values v ∘ Sum.inl))
        ((A.values u ∘ Sum.inr) + (B.values v ∘ Sum.inr)) := by
    have h := mixed A B u v 1
    rw [one_smul] at h
    exact congrArg (fun f => f ∘ Sum.inl) h
  rw [act_iff,he]
  change Sum.elim (A.values u ∘ Sum.inl) (B.values v ∘ Sum.inl) = 0 ∧
      (A.values u ∘ Sum.inr) + (B.values v ∘ Sum.inr) = y ↔ _
  simp only [act_iff,elim_zero]
  aesop

theorem act_meet :
    (A.meet B).act (fun t => Sum.elim (u t) (v t)) y ↔ A.act u y ∧ B.act v y := by
  have he : (A.meet B).values (fun t => Sum.elim (u t) (v t)) =
      Sum.elim (Sum.elim (Sum.elim (A.values u ∘ Sum.inl) (B.values v ∘ Sum.inl))
        (-(A.values u ∘ Sum.inr) + (B.values v ∘ Sum.inr))) (A.values u ∘ Sum.inr) := by
    have h := mixed A B u v (-1)
    rw [neg_one_smul] at h
    exact h
  rw [act_iff,he]
  change Sum.elim (Sum.elim (A.values u ∘ Sum.inl) (B.values v ∘ Sum.inl))
      (-(A.values u ∘ Sum.inr) + (B.values v ∘ Sum.inr)) = 0 ∧ (A.values u ∘ Sum.inr) = y ↔ _
  simp only [act_iff,elim_zero,neg_add_eq_zero]
  aesop

theorem act_scale (a : ℝ) :
    (A.scale a).act u ((Real.exp a : ℂ) • y) ↔ A.act u y := by
  classical
  have he : (A.scale a).values u = Sum.elim (A.values u ∘ Sum.inl)
      ((Real.exp a : ℂ) • (A.values u ∘ Sum.inr)) := by
    unfold values scale
    rw [← mulVec_mulVec,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add,
      smul_mulVec,one_mulVec,one_mulVec]
  rw [act_iff,act_iff,he]
  change (A.values u ∘ Sum.inl) = 0 ∧
    (Real.exp a : ℂ) • (A.values u ∘ Sum.inr) = (Real.exp a : ℂ) • y ↔ _
  rw [smul_right_inj (show (Real.exp a : ℂ) ≠ 0 by simp)]

end System
end
end ZilberPink.Spectrum.Presentation
