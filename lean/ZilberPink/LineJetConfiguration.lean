import ZilberPink.LineJetFlags
import ZilberPink.LineJetScale
import ZilberPink.ODFrame

/-! Scalar tests on one joint configuration of horizontal flag jets,
a nonsingular matrix and the bracket with raised indices. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Coordinates
noncomputable section

variable {r : ℕ} {x : ℂ} {A : Data r}

inductive Test (r : ℕ) where
  | form
  | operation
  | flag (j : Fin r) (length : ℕ)

def arity (a : Fin r → ℤ) : Test r → ℕ
  | .form => 2
  | .operation => 3
  | .flag j l => l * size a j

def copyIndex (a : Fin r → ℤ) : Test r → Type
  | .form => Unit
  | .operation => Unit
  | .flag j l => Fin (l * size a j) → Fin l

instance (a : Fin r → ℤ) (t : Test r) : Fintype (copyIndex a t) := by
  cases t <;> unfold copyIndex <;> infer_instance

def Flow.configuration (F : Flow A x) (a : Fin r → ℤ) (Q : Mat r) (t : Test r) :
    OrbitDescent.Copies (Fin r) (Fin (arity a t)) (copyIndex a t) :=
  match t with
  | .form => formTensor Q
  | .operation => operationTensor A x Q
  | .flag j l => F.flagTensor a j l

/-- Zero tensors, which occur for the zero operation, impose no projective condition. -/
abbrev Flow.Active (F : Flow A x) (a : Fin r → ℤ) (Q : Mat r) :=
  {t : Test r // F.configuration a Q t ≠ 0}

def Flow.Ratios (F : Flow A x) (a : Fin r → ℤ) (Q : Mat r) :=
  OrbitDescent.ConfigurationRatios (fun t : F.Active a Q => F.configuration a Q t.val)

def JointRatios (a : Fin r → ℤ) (A : Data r) (x : ℂ) : Prop :=
  ∃ (F : Flow A x) (Q : Mat r), Q.det ≠ 0 ∧ F.Ratios a Q

theorem Flow.ratios_iff {F : Flow A x} {a : Fin r → ℤ} {Q : Mat r} :
    F.Ratios a Q ↔ ∀ σ : ArithmeticAut, ∃ M : Mat r, M.det ≠ 0 ∧ ∀ t,
      OrbitDescent.LineMoves (F.configuration a Q t) (OrbitDescent.conjugate σ (F.configuration a Q t)) M := by
  let H := fun t : F.Active a Q => F.configuration a Q t.val
  have hn : ∀ t, H t ≠ 0 := fun t => t.property
  change OrbitDescent.ConfigurationRatios H ↔ _
  rw [OrbitDescent.configurationRatios_iff_move H hn]
  constructor
  · intro h σ
    obtain ⟨M,hM,hm⟩ := h σ
    refine ⟨M,hM,fun t => ?_⟩
    by_cases ht : F.configuration a Q t = 0
    · rw [ht]
      refine ⟨1,one_ne_zero,?_⟩
      rw [map_zero,one_smul]
      funext i w
      exact (map_zero σ).symm
    exact hm ⟨t,ht⟩
  intro h σ
  obtain ⟨M,hM,hm⟩ := h σ
  exact ⟨M,hM,fun t => hm t.val⟩

end
end ZilberPink.Fuchsian.FilteredLine.LineJet
