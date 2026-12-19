import ZilberPink.YWInfimum
import ZilberPink.YFMarking

/-!
# The scalar relaxation depends only on the semisimple character
-/

namespace ZilberPink.Energy

open Matrix Arithmetic Set Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ τ : F →* Mat r}

namespace Hermitian.LogField

variable (f : LogField X τ) {A : Mat r} (hi : Function.Injective A.mulVec)
    (h : ∀ a, A * ρ a = τ a * A)

include hi in
private theorem nonzero {v : Vec r} (hv : v ≠ 0) : A.mulVec v ≠ 0 :=
  fun e => hv (hi (e.trans (mulVec_zero _).symm))

noncomputable def change : LogField X ρ where
  value x v := f.value x (A.mulVec v)
  homogeneous p := by
    intro a ha v hv
    dsimp only
    rw [mulVec_smul, f.homogeneous _ _ ha _ (nonzero hi hv)]
  deck a p v := by
    rw [f.deck, mulVec_mulVec, mulVec_mulVec, h]
  integrable D L v hv := f.integrable D L _ (nonzero hi hv)

theorem change_bounded {U : Set ℂ} {e : ℝ} (hb : f.Bounded U e) :
    (f.change hi h).Bounded U e :=
  fun D L hu _ hv => hb D L hu _ (nonzero hi hv)

end Hermitian.LogField

namespace Cut

variable (P : Finset ℂ) (t : ℝ)
    [(matrixRep ρ).IsSemisimpleRepresentation] [(matrixRep τ).IsSemisimpleRepresentation]

theorem scalarValues_subset (h : ∀ a, (ρ a).trace = (τ a).trace) :
    scalarValues X τ P t ⊆ scalarValues X ρ P t := by
  obtain ⟨A, ha, hi⟩ := intertwines_of_character h
  have hk := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr ha)
  rintro e ⟨he, f, hf⟩
  exact ⟨he, f.change hk hi, f.change_bounded hk hi hf⟩

theorem scalarEnergy_eq (h : ∀ a, (ρ a).trace = (τ a).trace) :
    scalarEnergy X ρ P t = scalarEnergy X τ P t :=
  congrArg sInf (Subset.antisymm (scalarValues_subset P t fun a => (h a).symm) (scalarValues_subset P t h))

end Cut
end ZilberPink.Energy
