import ZilberPink.BKUAnchorSimpleIdeal
import ZilberPink.GradingLieNormalizer
import ZilberPink.RationalCurves.Neat
import ZilberPink.IrredFactorsList

/-! # Rational simplicity of the moving adjoint

The moving monodromy Lie algebra is the image of the original one
under a rational bracket-preserving map. Pull ideals back along this
surjection. No hypothesis on the generators or the level is needed.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

private theorem ad_map (σ : ℂ ≃+* ℂ) (A : Mat r) :
    (D.E.ad A).map σ = D.E.ad (A.map σ) := by
  have he : (EndHodge.ad A).map σ = EndHodge.ad (A.map σ) := by
    rw [EndHodge.ad, Matrix.map_sub _ σ.map_sub]
    change (EndHodge.pair A 1).map σ.toRingHom - (EndHodge.pair 1 A).map σ.toRingHom = _
    rw [EndHodge.pair_map, EndHodge.pair_map, Matrix.map_one _ σ.toRingHom.map_zero σ.toRingHom.map_one]
    rfl
  have hl : D.E.L.map σ = D.E.L := D.E.coordinates.rational_q σ
  simp only [IntegralEmbedding.ad_apply, Matrix.map_mul, hl, he, D.E.rational_A]

private theorem ad_bracket {A T : Mat r} (ha : A ∈ lieSpace (V.rational_algebraicMonodromy z))
    (ht : T ∈ lieSpace (V.rational_algebraicMonodromy z)) :
    D.E.ad (A * T - T * A) = D.E.ad A * D.E.ad T - D.E.ad T * D.E.ad A := by
  have hm {U : Mat r} (hu : U ∈ lieSpace (V.rational_algebraicMonodromy z)) (v : Vec D.s) :
      D.E.basisMap ((D.E.ad U).mulVec v) = U * D.E.basisMap v - D.E.basisMap v * U :=
    IntegralEmbedding.ad_mulVec D.monodromy
      (fun _ hw => (V.rational_algebraicMonodromy z).commutator_mem_lie hu hw) v
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply D.E.basisMap_injective
  rw [hm ((V.rational_algebraicMonodromy z).commutator_mem_lie ha ht),
    sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, hm ha, hm ht, hm ht, hm ha]
  noncomm_ring

/-- The moving adjoint inherits the absence of nonzero proper rational Lie ideals. -/
theorem moving_simple (h : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z))) :
    NoProperRationalIdeal (lieSpace (D.moving.variation.rational_algebraicMonodromy z)) := by
  rw [← D.map_monodromy_eq]
  intro J hr hj hb
  let H := V.rational_algebraicMonodromy z
  let K := lieSpace H ⊓ J.comap D.E.ad
  have hk : RationalSpace K := by
    rintro σ T ⟨ht, hu⟩
    refine ⟨GradingLie.rational_lie H σ T ht, ?_⟩
    change D.E.ad (T.map σ) ∈ J
    rw [← D.ad_map σ]
    exact hr σ _ hu
  have hc : ∀ A ∈ lieSpace H, ∀ T ∈ K, A * T - T * A ∈ K := by
    rintro A ha T ⟨ht, hu⟩
    refine ⟨H.commutator_mem_lie ha ht, ?_⟩
    change D.E.ad (A * T - T * A) ∈ J
    rw [D.ad_bracket ha ht]
    exact hb _ ⟨A, ha, rfl⟩ _ hu
  rcases h K hk inf_le_left hc with he | he
  · left
    refine bot_unique fun A ha => ?_
    obtain ⟨T, ht, rfl⟩ := hj ha
    have hz : T = 0 := he.le ⟨ht, ha⟩
    simp [hz]
  right
  refine le_antisymm hj ?_
  rintro _ ⟨T, ht, rfl⟩
  exact (he.ge ht).2

end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
## Neat monodromy preserves Lie ideals

On a smooth base the moving adjoint Lie algebra is semisimple.
Neat monodromy preserves each of its simple ideals and therefore
every sum of simple ideals. For a rational ideal the normalizer
is algebraic over the rationals, so the full algebraic monodromy
group preserves the ideal as well.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section
variable {r : ℕ}

namespace Variation.MonodromySplit

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X}

theorem preserves_any_ideal_of_neat (D : V.MonodromySplit hs z) (J : LieIdeal ℂ (D.movingLie ℂ))
    (h : NeatLevel (D.moving.variation.monodromyGroup z)) :
    ∀ g ∈ D.moving.variation.monodromyGroup z,
      MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J) := by
  letI := D.isSemisimple_movingLie ℂ
  have ht : J ≤ sSup {I | IsAtom I} := by
    rw [LieAlgebra.IsSemisimple.sSup_atoms_eq_top]
    exact le_top
  obtain ⟨S, hS, he⟩ := (LieAlgebra.IsSemisimple.booleanGenerators ℂ _).atomistic J ht
  have hi (I : LieIdeal ℂ (D.movingLie ℂ)) : D.idealCoordinates I =
      I.toSubmodule.map (D.movingLieEquiv ℂ).symm.toLinearMap :=
    Submodule.comap_equiv_eq_map_symm _ _
  have hj : D.idealCoordinates J = ⨆ I ∈ S, D.idealCoordinates I := by
    simp_rw [hi]
    rw [he, LieSubmodule.sSup_toSubmodule_eq_iSup, Submodule.map_iSup]
    simp only [Submodule.map_iSup]
  intro g hg
  change D.idealCoordinates J ≤ (D.idealCoordinates J).comap g.l.mulVecLin
  rw [hj]
  refine iSup_le fun I => iSup_le fun hI v hv => ?_
  have hle : D.idealCoordinates I ≤ ⨆ K ∈ S, D.idealCoordinates K :=
    le_iSup_of_le I (le_iSup (fun _ : I ∈ S => D.idealCoordinates I) hI)
  exact hle (D.preserves_ideal_of_neat I (hS hI) h g hg hv)

end Variation.MonodromySplit

variable {B : ModelObj} {V : Variation B.M r} {z : B.X}

theorem NeatLevel.normalizes_ideal (hn : NeatLevel (V.monodromyGroup z))
    {J : Submodule ℂ (Mat r)} (hr : RationalSpace J)
    (hJ : J ≤ lieSpace (V.rational_algebraicMonodromy z))
    (hb : ∀ X ∈ lieSpace (V.rational_algebraicMonodromy z), ∀ T ∈ J, X * T - T * X ∈ J) :
    V.algebraicMonodromy z ⊆ normalizer J := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  have he : (D.movingLie ℂ).toSubmodule = lieSpace (V.rational_algebraicMonodromy z) :=
    congrArg LieSubalgebra.toSubmodule D.movingLie_complex
  let I : LieIdeal ℂ (D.movingLie ℂ) :=
    { toSubmodule := J.comap (D.movingLie ℂ).toSubmodule.subtype
      lie_mem := fun {A T} hT => hb A.val (he.le A.property) T.val hT }
  apply matrixClosure_le _ (rational_normalizer hr)
  rintro _ ⟨γ, rfl⟩
  refine ⟨(V.transportChange γ).det_left_ne_zero, fun X hx => ?_⟩
  obtain ⟨v, hv⟩ := (D.movingLieEquiv ℂ).surjective ⟨X, he.ge (hJ hx)⟩
  have hi : v ∈ D.idealCoordinates I := by
    change D.movingLieEquiv ℂ v ∈ I
    rw [hv]
    exact hx
  have hy := D.preserves_any_ideal_of_neat I (hn.moving D) _ ⟨γ, rfl⟩ hi
  have ht := D.moving.end_transport γ v
  rw [V.based_loop] at ht
  change EndHodge.unpack (D.E.A.mulVec ((D.moving.variation.transportChange γ).l.mulVec v)) ∈ J at hy
  rw [ht, show EndHodge.unpack (D.E.A.mulVec v) = X from congrArg Subtype.val hv] at hy
  rwa [Matrix.inv_eq_right_inv (V.transportChange γ).lv]

theorem Variation.NoProperAdjointSubspace.ideal_of_neat
    (ha : V.NoProperAdjointSubspace (A := B) z) (hn : NeatLevel (V.monodromyGroup z)) :
    NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)) :=
  fun J hr hJ hb => ha J hr hJ (hn.normalizes_ideal (B := B) hr hJ hb)

end
end ZilberPink.Coordinates

/-!
## Neat moving factors on a smooth base

Pass to a representation preserving orbit dimensions, with a
single stationary summand. Decompose the moving
adjoint by proper rational invariant subspaces. Neatness is
inherited at each partition and makes every rational Lie ideal
invariant. Taking the moving adjoint in the last step gives
rationally irreducible representations and preserves simplicity.
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open WeightedVariation SpinSweep
noncomputable section
variable {B : ModelObj} {z : B.X}
local notation "W" => WeightedVariation B.M 0

/-- A moving system with both rationally irreducible monodromy
representation and rationally simple monodromy Lie algebra. -/
structure NeatFactor (z : B.X) (U : W) : Prop extends Factor (B := B) z U where
  neat : NeatLevel (U.V.monodromyGroup z)
  simple : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z))

theorem neat_decompose (U : W) (hn : NeatLevel (U.V.monodromyGroup z))
    (hf : U.V.FullMonodromyLie B.smooth z) (hr : U.V.monodromyDimension z = U.r) (hp : 0 < U.r) :
    ∃ L : List W, (∀ T ∈ L, NeatFactor (B := B) z T) ∧
      (sum L).r = U.r ∧ Preserves (B := B) U (sum L) := by
  refine decompose_with (fun T => NeatLevel (T.V.monodromyGroup z))
    (NeatFactor (B := B) z) ?_ ?_ U hn hf hr hp
  · intro T ht D
    have hb : NeatLevel ((T.V.based B.smooth z).monodromyGroup z) := by
      rwa [Variation.based_monodromyGroup]
    exact ⟨hb.endomorphisms.subsystem D.first, hb.endomorphisms.subsystem D.second⟩
  intro T ht hT hdim hpos hu
  obtain ⟨D⟩ := T.V.exists_monodromySplit_smooth B.smooth z
  have hD := D.rank_eq.trans hdim
  refine ⟨D.moving.weighted, ?_, hD, moving hT D⟩
  exact ⟨factor_of_adjoint D (by omega) hu, ht.moving D, D.moving_simple (hu.ideal_of_neat ht)⟩

/-- A single list works on every irreducible closed subvariety,
including individual points. The fixed summand need not have small rank. -/
theorem neat_list {r : ℕ} {V : Variation B.M r} (hg : NeatLevel (V.monodromyGroup z)) :
    ∃ (L : List W) (C : W), (∀ T ∈ L, NeatFactor (B := B) z T) ∧ C.V.data.p (whole B.X) = 0 ∧
      Preserves (B := B) V.asWeighted (sum (L ++ [C])) := by
  refine list_with (z := z) (NeatFactor (B := B) z) ?_
  intro D hs
  obtain ⟨L, hL, _, h⟩ := neat_decompose (B := B) D.moving.weighted (hg.moving D) D.fullLie (D.moving_rank_at z) hs
  exact ⟨L, hL, h⟩

end
end ZilberPink.Coordinates.IrreducibleFactors
