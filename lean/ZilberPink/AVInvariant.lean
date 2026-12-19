import ZilberPink.AVBased
import ZilberPink.AVVariation
import ZilberPink.ENVariation
import ZilberPink.EASaturation

/-!
# Invariant subspaces of the endomorphism variation

In a common reference marking, a rational subspace preserved by
the generic group and the monodromy gives an integral subvariation.
The real orbit transports a splitting frame with its Hodge labels
from the reference point to every marking.
-/

namespace ZilberPink.Coordinates

open Set

variable {r s : ℕ}

theorem EndHodge.maps_of_orbit {w : ℤ} {a : Fin r → ℤ} {B C T : Mat r}
    {Q R : Matrix (Fin r) (Fin r) ℚ} (hB : Polarized w a Q B) (hC : Polarized w a R C)
    (hr : T.map (starRingEnd ℂ) = T) (he : ∀ p, step a C p = step a (T * B) p) :
    WeightZeroMap (action T) (label a) (action B) (label a) (action C) := by
  intro z hz
  have ht : ∀ p, T.mulVec '' step a B p = step a C p :=
    fun p => (columnSpace_mul _ _ _).symm.trans (he p).symm
  rw [← action_torusOperator w a hB.basis hz, ← action_torusOperator w a hC.basis hz,
    ← action_mul, ← action_mul, intertwine_torusOperator hB hC hr ht]

namespace Variation

open EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

theorem nonempty_endSubsystem (E : IntegralEmbedding (r*r) s)
    (hg : ∀ T ∈ V.genericGroup z, MapsTo (action T).mulVec E.space E.space)
    (hm : ∀ e ∈ V.monodromyGroup z, MapsTo (action e.l).mulVec E.space E.space) :
    Nonempty ((V.based hs z).endomorphisms.Subsystem E) := by
  classical
  let W := V.based hs z
  have hG := V.rational_genericGroup hs z
  let B := V.H z z
  have hB := V.polarized z z (V.covers z)
  have ht (u : ℂ) (hu : u ≠ 0) :
      MapsTo (torusOperator 0 (EndHodge.label V.label) (action B) u).mulVec E.space E.space := by
    rw [← action_torusOperator V.weight V.label hB.basis hu]
    exact hg _ (V.torus_subset_genericGroup z (torusOperator_mem _ _ _ hB.basis hu))
  obtain ⟨b,C,hC,he⟩ := E.exists_frame (action_det_ne hB.basis) ht

  have hm' (i x : X) : ∃ C' : Mat s, x ∈ W.patch i →
      C'.det ≠ 0 ∧ E.Compatible W.endomorphisms.label (W.endomorphisms.H i x) b C' := by
    by_cases hi : x ∈ W.patch i
    · obtain ⟨_, T, hT, hf⟩ := V.based_in_orbit hs z hi
      have hp := W.polarized i x hi
      have hv := realIdentityGroup_subset hT
      obtain ⟨C',hc⟩ := E.move_frame (action_det_ne hB.basis) (action_det_ne hp.basis) hC he
        (action_det_ne (hG.det_ne hv)) (hg T hv) (maps_of_orbit hB hp (JoinedIn.target_mem hT).2 hf)
      exact ⟨C',fun _ => hc⟩
    · exact ⟨0,fun hx => (hi hx).elim⟩
  choose H hH using hm'
  refine ⟨⟨rfl, b, H, fun i x hi => (hH i x hi).1, fun i x hi => (hH i x hi).2, ?_⟩⟩
  intro i j x hi hj
  change MapsTo ((pair (W.change i j x) (W.change j i x)).map (Int.castRingHom ℂ)).mulVec E.space E.space
  rw [W.endomorphism_change hi hj]
  exact hm _ (V.based_transition hs z hi hj)

theorem exists_endSubsystem (U : Submodule ℂ (Vec (r*r)))
    (hr : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U)
    (hg : ∀ T ∈ V.genericGroup z, MapsTo (action T).mulVec U U)
    (hm : ∀ e ∈ V.monodromyGroup z, MapsTo (action e.l).mulVec U U) :
    ∃ (s : ℕ) (E : IntegralEmbedding (r*r) s),
      E.space = U ∧ Nonempty ((V.based hs z).endomorphisms.Subsystem E) := by
  obtain ⟨s, A, L, hl, he⟩ := exists_integral_embedding U hr
  let E : IntegralEmbedding (r*r) s := ⟨A,L,hl⟩
  change E.space = U at he
  rw [← he] at hg hm
  exact ⟨s, E, he, V.nonempty_endSubsystem hs z E hg hm⟩

end Variation
end ZilberPink.Coordinates
