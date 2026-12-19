import ZilberPink.CharacterSystem
import ZilberPink.YPTrace
import ZilberPink.Energy.Transport

/-!
# Trace functions over finite coefficient rings
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {K : Type*} [CommRing K] {X Y : Plane} {r : ℕ}

def TraceOver (X : Plane) (r : ℕ) (χ : X.G → K) : Prop :=
  ∃ σ : X.G →* Matrix (Fin r) (Fin r) K, ∀ a, (σ a).trace = χ a

theorem TraceOver.map {L : Type*} [CommRing L] (h : K →+* L) {χ : X.G → K} (he : TraceOver X r χ) :
    TraceOver X r (h ∘ χ) := by
  obtain ⟨σ,hσ⟩ := he
  refine ⟨h.mapMatrix.toMonoidHom.comp σ,fun a => ?_⟩
  change (h.mapMatrix (σ a)).trace = h (χ a)
  rw [RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,hσ]

theorem TraceOver.transfer_iff (k : X.G ≃* Y.G) (χ : X.G → K) :
    TraceOver X r χ ↔ TraceOver Y r (transfer k χ) := by
  constructor
  · rintro ⟨σ,hσ⟩
    exact ⟨σ.comp k.symm.toMonoidHom,fun a => hσ _⟩
  rintro ⟨σ,hσ⟩
  exact ⟨σ.comp k.toMonoidHom,fun a => (hσ (k a)).trans (congrArg χ (k.symm_apply_apply a))⟩

theorem finite_traces [Finite K] (hn : X.P.Nonempty) : {χ : X.G → K | TraceOver X r χ}.Finite := by
  obtain ⟨t,H⟩ := punctured_scale X.P X.w hn
  obtain ⟨A,hA⟩ := H.axis
  obtain ⟨S,hS⟩ := hA.generators H.base H.deck
  let M := Matrix (Fin r) (Fin r) K
  have he := finite_homs_with_values S hS.finite hS.generates (univ : Set M) finite_univ
  have hf := he.image (fun f : X.G →* M => fun a => (f a).trace)
  exact hf.subset (fun _ ⟨σ,hσ⟩ => ⟨σ,fun _ => mem_univ _,funext hσ⟩)

end
end ZilberPink.Energy.Characters
