import ZilberPink.AAJDerivative

/-!
# Simultaneous rank preservation

The joint point group can be smaller than the product of
the point groups. Its tangent kernel still preserves both
filtrations if that is true for the separate tangent kernels.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open HodgeSum
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {w w' : ℤ} {U V : WeightedVariation M w} {A B : WeightedVariation M w'}

theorem point_rank_plus_of_representation (h : U.V.LocalHodgeRepresentation A.V)
    (k : V.V.LocalHodgeRepresentation B.V) (x : X) (hU : U.V.pointOrbitRank x = A.V.pointOrbitRank x)
    (hV : V.V.pointOrbitRank x = B.V.pointOrbitRank x) :
    (U.plus V).V.pointOrbitRank x = (A.plus B).V.pointOrbitRank x := by
  obtain ⟨φ,hφ⟩ := h.preferred x
  obtain ⟨ψ,hψ⟩ := k.preferred x
  let W := (U.plus V).V
  let P := projLeft U.r V.r
  let Q := projRight U.r V.r
  have hw := U.weight.trans V.weight.symm
  have hp : W.ChartQuotient U.V x x P x :=
    ⟨W.covers x, U.V.covers x, U.V.directSum_compatible_left V.V hw (W.covers x)⟩
  have hq : W.ChartQuotient V.V x x Q x :=
    ⟨W.covers x, V.V.covers x, U.V.directSum_compatible_right V.V hw (W.covers x)⟩
  obtain ⟨F,hF,eF⟩ := hp.compose_representation rfl hφ.self
  obtain ⟨G,hG,eG⟩ := hq.compose_representation hw hψ.self
  let H := fun T => block (F T) (G T)
  have hH : W.ChartRepresentation (A.plus B).V x x H x := by
    refine ⟨W.covers x,(A.plus B).V.covers x,hF.2.2.1.sumMatrix hG.2.2.1,fun z hz => ?_⟩
    change block (F _) (G _) = torusOperator A.V.weight (Fin.append A.V.label B.V.label)
      (block (A.V.H x x) (B.V.H x x)) z
    rw [hF.2.2.2 z hz,hG.2.2.2 z hz,torus_block _ _ _ (A.V.polarized _ _ (A.V.covers x)).basis
      (B.V.polarized _ _ (B.V.covers x)).basis,B.weight.trans A.weight.symm]
  have hL : ∀ T ∈ W.markedGroup x x, (projLeft A.r B.r).l (H T) = φ (P.l T) :=
    fun T ht => ((projLeft _ _).l_eq (project_left (F T) (G T))).trans (eF T ht)
  have hR : ∀ T ∈ W.markedGroup x x, (projRight A.r B.r).l (H T) = ψ (Q.l T) :=
    fun T ht => ((projRight _ _).l_eq (project_right (F T) (G T))).trans (eG T ht)
  apply sub_eq_zero.mp
  refine (hH.projection.increment (W.covers x)).trans (Filtered.rank_eq_zero_of_le ?_)
  rintro T ⟨ht,h₀⟩
  have hl := hH.projected_ker hφ.self hp rfl hL hU ht h₀
  have hr := hH.projected_ker hψ.self hq hw hR hV ht h₀
  rw [U.V.directSum_lie_block V.V hw x ht]
  exact (block_mem_parabolic _ _ _ _ _ _).mpr ⟨hl,hr⟩

end ZilberPink.Coordinates.WeightedVariation
