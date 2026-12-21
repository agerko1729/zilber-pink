import ZilberPink.BKUCoupledAdjoint
import ZilberPink.BKUAnchorMonodromyRank
import ZilberPink.PeriodMovingCover
import ZilberPink.ABATorus

/-!
# Filtered rank of algebraic monodromy in any marking

On a smooth base the moving adjoint has generic orbit dimension
equal to the filtered rank of the monodromy Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open Set Module
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}

def monodromyOrbitRank (V : Variation M r) (x : X) : ℤ :=
  Filtered.rank (parabolicSpace V.label (V.H x x)) (lieSpace (V.rational_algebraicMonodromy x))

def OrbitFromMonodromy (V : Variation M r) : Prop :=
  ∃ x, V.monodromyOrbitRank x = V.data.a (whole X)

variable {B : ModelObj} {V : Variation B.M r} {z : B.X}

theorem MonodromySplit.orbitRank_at (D : V.MonodromySplit B.smooth z) (x : B.X) :
    V.monodromyOrbitRank x = D.moving.variation.data.a (whole B.X) := by
  obtain ⟨E,h⟩ := CoupledLie.exists_adjoint V x D
  let H := lieSpace (V.rational_algebraicMonodromy x)
  let G := lieSpace (D.moving.variation.rational_genericGroup B.smooth x)
  have he : H.map E.ad = G := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨T,hT,rfl⟩
      exact h.maps_lie hT
    have hd : finrank ℂ G = D.s := by
      have ht : lieSpace (D.moving.variation.rational_algebraicMonodromy x) = G := D.fullLie.at_point x
      rw [←ht]
      exact D.moving_rank_at x
    have hb : E.basisMap.range = H := IntegralEmbedding.basisMap_range h.space
    rw [hd,←hb,←LinearMap.range_comp,LinearMap.finrank_range_of_inj h.ad_injective,finrank_pi,Fintype.card_fin]
  rw [D.moving.variation.domain_eq_generic_rank x]
  change Filtered.rank _ H = Filtered.rank _ G
  rw [←he]
  symm
  apply Filtered.rank_map_of_iff
  intro T hT
  obtain ⟨v,rfl⟩ := (IntegralEmbedding.basisMap_range h.space).ge hT
  exact h.parabolic_iff v

theorem MonodromySplit.orbitFromMonodromy_iff (D : V.MonodromySplit B.smooth z) :
    V.OrbitFromMonodromy ↔ D.moving.variation.data.a (whole B.X) = V.data.a (whole B.X) := by
  constructor
  · rintro ⟨x,h⟩
    exact (D.orbitRank_at x).symm.trans h
  exact fun h => ⟨z,(D.orbitRank_at z).trans h⟩

theorem OrbitFromMonodromy.at_point (h : V.OrbitFromMonodromy) (x : B.X) :
    V.monodromyOrbitRank x = V.data.a (whole B.X) := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth x
  exact (D.orbitRank_at x).trans (D.orbitFromMonodromy_iff.mp h)

theorem FullMonodromyLie.orbitFromMonodromy (h : V.FullMonodromyLie B.smooth z) :
    V.OrbitFromMonodromy := by
  refine ⟨z,?_⟩
  rw [monodromyOrbitRank,V.domain_eq_generic_rank z,show lieSpace _ = lieSpace _ from h]

end
end ZilberPink.Coordinates.Variation
