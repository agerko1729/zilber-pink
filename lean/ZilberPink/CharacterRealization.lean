import ZilberPink.CharacterTransport
import ZilberPink.RepresentationTrace
import ZilberPink.ZVRelative
import ZilberPink.ZKCharacters

/-!
# Energy is well defined by an integral character in a fixed rank
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Hermitian Cut Arithmetic

variable {X Y : Plane} {r : ℕ} {χ : X.G → ℤ} {ρ σ : X.G →* Mat r}

/-- The integers specify all traces. No arithmetic structure
on the entries of the complex representation is required. -/
structure Realizes (χ : X.G → ℤ) (ρ : X.G →* Mat r) : Prop where
  semi : (matrixRep ρ).IsSemisimpleRepresentation
  tr : ∀ a, (ρ a).trace = (χ a:ℂ)

theorem Realizes.values (h : Realizes χ ρ) (h' : Realizes χ σ) :
    wholeValues X.cover ρ = wholeValues X.cover σ := by
  haveI := h.semi
  haveI := h'.semi
  exact wholeValues_eq (fun a => (h.tr a).trans (h'.tr a).symm)

theorem Realizes.transport (h : Realizes χ ρ) (k : X.G ≃* Y.G) :
    Realizes (transfer k χ) (ρ.comp k.symm.toMonoidHom) := by
  haveI := h.semi
  refine ⟨semisimple_comp_of_dense (matrixRep ρ) k.symm.toMonoidHom ?_,fun a => h.tr _⟩
  intro g _ _ _ h
  exact h _ ⟨k g,congrArg (matrixRep ρ) (k.symm_apply_apply g)⟩

def Positive (X : Plane) (r : ℕ) (χ : X.G → ℤ) : Prop :=
  ∃ ρ : X.G →* Mat r, Realizes χ ρ ∧ (wholeValues X.cover ρ).Nonempty ∧ 0 < wholeEnergy X.cover ρ

def value (X : Plane) (r : ℕ) (χ : X.G → ℤ) : ℝ := by
  classical
  exact if h : Positive X r χ then wholeEnergy X.cover h.choose else 0

theorem Positive.energy_eq (h : Positive X r χ) (hρ : Realizes χ ρ) :
    value X r χ = wholeEnergy X.cover ρ := by
  rw [value,dif_pos h]
  exact congrArg sInf (h.choose_spec.1.values hρ)

theorem Positive.pos (h : Positive X r χ) : 0 < value X r χ := by
  rw [h.energy_eq h.choose_spec.1]
  exact h.choose_spec.2.2

theorem Positive.nonempty (h : Positive X r χ) (hρ : Realizes χ ρ) : (wholeValues X.cover ρ).Nonempty :=
  (h.choose_spec.1.values hρ) ▸ h.choose_spec.2.1

theorem Positive.scalar (h : Positive X r χ) {t E : ℝ}
    (H : PuncturedLine X.cover X.P (point X.w) t) (he : value X r χ ≤ E) :
    χ ∈ scalarCharacters X.cover X.P t r (16*E) := by
  obtain ⟨ρ,hρ,he',_⟩ := show ∃ ρ : X.G →* Mat r, Realizes χ ρ ∧
    (wholeValues X.cover ρ).Nonempty ∧ 0 < wholeEnergy X.cover ρ from h
  refine ⟨ρ,hρ.tr,(H.scalar_le ρ).trans ?_⟩
  rw [h.energy_eq hρ] at he
  unfold wholeEnergy at he
  linarith only [H.compact_le_whole he',he]

end
end ZilberPink.Energy.Characters
