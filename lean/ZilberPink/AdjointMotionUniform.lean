import ZilberPink.AdjointMotionReadings
import ZilberPink.AdjointMotionExpressions
import ZilberPink.AdjointMotionComparison

/-! The ambiguity between a character value and the opposite power traces is uniformly finite. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

open AffineTest

variable {r s : ℕ}

abbrev Index (r s : ℕ) := (Fin r × Fin r) ⊕ (Fin s × Fin s)

def left (z : Index r s → ℂ) : Mat r := fun i j => z (.inl (i,j))
def right (z : Index r s → ℂ) : Mat s := fun i j => z (.inr (i,j))
def pair (A : Mat r) (B : Mat s) : Index r s → ℂ := Sum.elim (fun i => A i.1 i.2) (fun j => B j.1 j.2)

private theorem entries_left : Entries (left (r:=r) (s:=s)) := fun i j => Expression.proj (.inl (i,j) : Index r s)
private theorem entries_right : Entries (right (r:=r) (s:=s)) := fun i j => Expression.proj (.inr (i,j) : Index r s)

def values (R : Mat r → Mat s → Prop) (t : Vec r) : Set ℂ :=
  {x | ∃ A B, R A B ∧ moments A = t ∧ B.trace = x}

def FiniteAmbiguity (R : Mat r → Mat s → Prop) : Prop :=
  ∃ d : ℕ, ∀ t, (values R t).Finite ∧ (values R t).ncard ≤ d

private theorem of_algebraic {R : Mat r → Mat s → Prop}
    (hR : Test {z : Index r s → ℂ | R (left z) (right z)})
    (h : ∀ (σ : ArithmeticAut) A B, R A B → R (A.map σ) (B.map σ))
    (ha : ∀ A B, R A B → (∀ i, IsAlgebraic ℚ (moments A i)) → IsAlgebraic ℚ B.trace) :
    FiniteAmbiguity R := by
  let S := {z : Index r s → ℂ | R (left z) (right z)}
  let f := fun z : Index r s → ℂ => moments (left z)
  let g := fun z : Index r s → ℂ => (right z).trace
  have he (t) : values R t = g '' {z ∈ S | f z = t} := by
    ext x
    exact ⟨fun ⟨A,B,h,hf,hg⟩ => ⟨pair A B,⟨h,hf⟩,hg⟩,fun ⟨z,⟨h,hf⟩,hg⟩ => ⟨left z,right z,h,hf,hg⟩⟩
  have hl : Entries (left (r:=r) (s:=s)) := entries_left
  have hr : Entries (right (r:=r) (s:=s)) := entries_right
  have hf (σ : ArithmeticAut) (z : Index r s → ℂ) : f (σ ∘ z) = σ ∘ f z := by
    ext i
    change (σ.toRingHom.mapMatrix (left z) ^ (i.val+1)).trace = σ.toRingHom ((left z ^ (i.val+1)).trace)
    rw [←map_pow,AddMonoidHom.map_trace]
    rfl
  have hg (σ : ArithmeticAut) (z : Index r s → ℂ) : g (σ ∘ z) = σ (g z) := (AddMonoidHom.map_trace σ.toRingHom (right z)).symm
  unfold FiniteAmbiguity
  simp only [he]
  exact uniform_readings (g:=g) (f:=f) hR (fun σ z => h σ (left z) (right z))
    (fun i => (hl.pow (i.val+1)).trace) hr.trace hf hg (fun z => ha (left z) (right z))

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

def Paired (A : Mat r) (B : Mat D.s) : Prop :=
  A ∈ V.algebraicMonodromy z ∧ B ∈ D.E.bracketGroup ∧ D.E.Acts A B

private theorem paired_test {I : Type} {F : (I → ℂ) → Mat r} {U : (I → ℂ) → Mat D.s}
    (hF : Entries F) (hU : Entries U) : Test {x | Paired D (F x) (U x)} :=
  (hF.group (V.rational_algebraicMonodromy z)).inter ((hU.group D.E.rational_bracketGroup).inter (hF.acts D.E hU))

private theorem paired_map (σ : ArithmeticAut) (A B) (h : Paired D A B) : Paired D (A.map σ) (B.map σ) :=
  ⟨(V.rational_algebraicMonodromy z).map_mem σ.toRingEquiv h.1,
    D.E.rational_bracketGroup.map_mem σ.toRingEquiv h.2.1,h.2.2.map σ.toRingHom⟩

theorem finite_moving : FiniteAmbiguity (Paired D) :=
  of_algebraic (paired_test D entries_left entries_right)
    (paired_map D) (fun _ _ h => moving_algebraic D.E ((V.rational_algebraicMonodromy z).det_ne h.1) h.2.2)

theorem finite_original : FiniteAmbiguity (fun B A => Paired D A B) :=
  of_algebraic (paired_test D entries_right entries_left)
    (fun σ B A => paired_map D σ A B) (fun _ _ h => original_algebraic D h.1 h.2.1 h.2.2)

end
end ZilberPink.AdjointMotion
