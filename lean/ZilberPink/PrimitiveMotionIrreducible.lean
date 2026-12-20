import ZilberPink.PrimitiveMotionIdeal
import ZilberPink.MultisectionAdjoint

/-!
# Rational irreducibility of the moving character in the absence of proper adjoint subspaces
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open EndHodge Matrix
namespace Variation

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}

/-- Rationality of a complex subspace is expressed by invariance
under all field automorphisms. Complex invariant subspaces without
this rationality property are allowed. -/
def RationallyIrreducible (V : Variation A.M r) (z : A.X) : Prop :=
  ∀ U : Submodule ℂ (Vec r), (∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U) →
    (∀ g v, v ∈ U → (V.piMatrices (A.M.point z) g).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤

theorem MonodromySplit.rationallyIrreducible (D : V.MonodromySplit A.smooth z) (h : V.NoProperAdjointSubspace z) :
    D.moving.variation.RationallyIrreducible (A:=A) z := by
  intro U hu hi
  let R := U.map D.E.basisMap
  have hr : RationalSpace R := by
    rintro σ _ ⟨v,hv,rfl⟩
    refine ⟨σ ∘ v,hu σ v hv,?_⟩
    rw [D.E.basisMap_apply,D.E.basisMap_apply]
    ext i j
    have he := σ.toRingHom.map_mulVec D.E.A v (Segre.index i j)
    rw [show D.E.A.map σ.toRingHom = D.E.A from D.E.rational_A σ] at he
    exact he.symm
  have hD : D.E.basisMap.range = lieSpace (V.rational_algebraicMonodromy z) :=
    IntegralEmbedding.basisMap_range D.monodromy
  have hle : R ≤ lieSpace (V.rational_algebraicMonodromy z) := by
    rw [←hD];rintro _ ⟨v,_,rfl⟩;exact ⟨v,rfl⟩
  have hm : V.algebraicMonodromy z ⊆ normalizer R := by
    apply matrixClosure_le _ (rational_normalizer hr)
    intro e he
    rw [←V.loopChange_top z] at he
    obtain ⟨g,_,rfl⟩ := he
    refine ⟨(V.loopChange z g).det_left_ne_zero,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨_,hi g v hv,?_⟩
    rw [D.moving.basis_pi,←V.loopChange_left,←V.loopChange_left,_root_.map_inv,RationalChange.inv_l,
      Matrix.inv_eq_right_inv (V.loopChange z g).lv]
  rcases h R hr hle hm with hb|ht
  · left
    apply bot_unique
    intro v hv
    have hz : D.E.basisMap v ∈ R := ⟨v,hv,rfl⟩
    rw [hb,Submodule.mem_bot] at hz
    exact D.E.basisMap_injective (hz.trans (map_zero _).symm)
  right
  apply top_unique
  intro v _
  have he : D.E.basisMap v ∈ R := by rw [ht,←hD];exact ⟨v,rfl⟩
  obtain ⟨w,hw,hv⟩ := he
  exact D.E.basisMap_injective hv ▸ hw

end Variation
end
end ZilberPink.Coordinates
