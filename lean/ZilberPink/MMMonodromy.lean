import ZilberPink.MMBracket
import ZilberPink.MJCenter
import ZilberPink.MIFull

/-!
# The adjoint bracket of the moving variation

The bracket matrix is injective and its image is precisely
the moving variation's monodromy Lie algebra. The same
matrix intertwines both the Hodge operators and parallel
transports with their endomorphism actions.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem map_monodromy_eq :
    (lieSpace (V.rational_algebraicMonodromy z)).map D.E.ad =
      lieSpace (D.moving.variation.rational_algebraicMonodromy z) := by
  refine le_antisymm (D.moving.based_map_monodromy_lie_le D.monodromy) ?_
  apply (D.moving.variation.lie_algebraicMonodromy_le hs z).trans
  rw [← D.moving.based_map_generic_lie D.monodromy]
  rintro _ ⟨A, ha, rfl⟩
  obtain ⟨B, hb, hc⟩ := D.actions_eq A ha
  have he := IntegralEmbedding.ad_eq_zero_of_commute D.monodromy hc
  rw [map_sub, sub_eq_zero] at he
  exact ⟨B, hb, he.symm⟩

theorem bracketMatrix_range :
    D.E.bracketMatrix.mulVecLin.range = D.moving.variation.monodromySpace z := by
  rw [IntegralEmbedding.bracketMatrix_range D.monodromy, D.map_monodromy_eq]
  rfl

theorem bracketMatrix_injective : Function.Injective D.E.bracketMatrix.mulVec := by
  change Function.Injective D.E.bracketMatrix.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change D.E.bracketMatrix.mulVec v = 0 at hv
  rw [D.E.bracketMatrix_mulVec] at hv
  let T := D.E.basisMap v
  have ht : T ∈ lie (V.algebraicMonodromy z) := IntegralEmbedding.basisMap_mem D.monodromy v
  have ht' : D.E.ad T = 0 := (unpackEquiv D.s).symm.injective (hv.trans (map_zero _).symm)
  have hbr (A : Mat r) (ha : A ∈ lie (V.algebraicMonodromy z)) : Commute T A :=
    IntegralEmbedding.commute_of_ad_eq_zero D.monodromy
      (fun _ h => (V.rational_algebraicMonodromy z).commutator_mem_lie ht h) ht' ha
  have hz : T = 0 := by
    apply V.eq_zero_of_central_derived z hs (V.lie_algebraicMonodromy_le_derivedSpan hs z ht)
    intro A ha
    obtain ⟨B, hb, he⟩ := D.actions_eq A ha
    simpa only [sub_add_cancel] using (he T ht).add_left (hbr B hb).symm
  exact D.E.basisMap_injective (hz.trans (map_zero _).symm)

theorem bracketMatrix_transport {x y : X} (γ : Path (M.point x) (M.point y)) :
    D.E.bracketMatrix * (D.moving.variation.transportChange γ).l =
      action (D.moving.variation.transportChange γ).l * D.E.bracketMatrix := by
  refine IntegralEmbedding.bracketMatrix_intertwine D.monodromy
    (fun _ ha _ hb => (V.rational_algebraicMonodromy z).commutator_mem_lie ha hb)
    ((V.based hs z).transportChange γ).det_left_ne_zero (D.moving.variation.transportChange γ).det_left_ne_zero ?_
  rw [← (V.based hs z).end_transport]
  exact D.moving.intertwine_transport γ

theorem bracketMatrix_torus {i x : X} (hi : x ∈ D.moving.variation.patch i) {a : ℂ} (ha : a ≠ 0) :
    let T := torusOperator 0 D.moving.label (D.moving.H i x) a
    D.E.bracketMatrix * T = action T * D.E.bracketMatrix := by
  let W := V.based hs z
  have hv := (W.polarized i x hi).basis
  have hw := D.moving.basis i x hi
  refine IntegralEmbedding.bracketMatrix_intertwine D.monodromy
    (fun _ hA _ hB => (V.rational_algebraicMonodromy z).commutator_mem_lie hA hB)
    (torus_invertible W.weight W.label _ hv (torusOperator_mem _ _ _ hv ha))
    (torus_invertible 0 D.moving.label _ hw (torusOperator_mem _ _ _ hw ha)) ?_
  rw [action_torusOperator _ _ hv ha]
  exact D.moving.compatible i x hi a ha

end ZilberPink.Coordinates.Variation.MonodromySplit
