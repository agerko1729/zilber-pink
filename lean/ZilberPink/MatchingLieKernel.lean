import ZilberPink.MatchingLieCentral
import ZilberPink.MJCenter
import ZilberPink.AAJDerivative

/-!
# A rank-preserving quotient at a generic point is faithful on monodromy Lie

The rational kernel preserves the filtration. It centralizes
the generic Lie algebra and meets the derived algebra trivially.
-/

namespace ZilberPink.Coordinates.Variation

open Set
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {z : X} {P : MTQuotient r s}

theorem ChartQuotient.injOn_monodromy_lie (h : V.ChartQuotient W z z P z) (hs : M.Smooth)
    (hw : V.weight = W.weight) (hm : V.dimPointLie z = V.data.g (whole X))
    (he : V.pointOrbitRank z = W.pointOrbitRank z) :
    InjOn P.l (lie (V.algebraicMonodromy z)) := by
  let U := lieSpace (V.rational_algebraicMonodromy z)
  let K := U ⊓ P.l.ker
  have hh := V.genericGroup_eq_of_max hs hm
  have hU : U ≤ V.pointLieSpace z := by
    intro T ht
    change T ∈ lie (V.markedGroup z z)
    rw [← hh]
    exact V.lie_algebraicMonodromy_le hs z ht
  have hr : RationalSpace K := by
    intro σ T hT
    refine ⟨(V.rational_algebraicMonodromy z).map_mem_lie σ hT.1,?_⟩
    change P.l (T.map σ) = 0
    rw [P.l_map,show P.l T = 0 from hT.2]
    ext
    simp
  have hp : K ≤ parabolicSpace V.label (V.H z z) := by
    have hk := (h.representation hw).ker_le_parabolic he
    have hF : (fderiv ℂ P.l 1).toLinearMap = P.l := by
      change (fderiv ℂ (LinearMap.toContinuousLinearMap P.l) 1).toLinearMap = _
      rw [ContinuousLinearMap.fderiv]
      rfl
    rw [hF] at hk
    exact (inf_le_inf_right _ hU).trans hk
  intro A hA B hB hAB
  apply sub_eq_zero.mp
  have hK : A - B ∈ K := ⟨U.sub_mem hA hB,by change P.l (A - B) = 0; rw [map_sub,hAB,sub_self]⟩
  apply V.eq_zero_of_central_derived z hs (V.lie_algebraicMonodromy_le_derivedSpan hs z hK.1)
  intro T ht
  rw [hh] at ht
  exact hr.commute_point_lie (V.polarized z z (V.covers z)) hp hK ht

end ZilberPink.Coordinates.Variation
