import ZilberPink.BKUAnchorProjector
import ZilberPink.BKUFieldProjector
import ZilberPink.MHConjugation
import ZilberPink.NFFinite
import ZilberPink.ABATorus

/-!
# Testing generic orbit dimension with algebraic monodromy

If the monodromy Lie algebra normalizes the point Lie algebra,
the orthogonal projector onto the latter has finite monodromy
orbit. The fixed part theorem then gives persistence of its Hodge
type. This argument allows disconnected algebraic monodromy.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix NormedSpace EndHodge
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)

theorem pointOrbitRank_of_monodromy_normalizes
    (hn : ∀ A ∈ lie (V.algebraicMonodromy z), ∀ T ∈ V.pointLieSpace z, A * T - T * A ∈ V.pointLieSpace z) :
    V.pointOrbitRank z = V.data.a (whole B.X) := by
  let W := V.endomorphisms.endomorphisms
  let v := V.gradingVector z
  let F := fun A : Mat r => (action (action A)).mulVec v
  have hf : (F '' V.algebraicMonodromy z).Finite := by
    apply (V.rational_algebraicMonodromy z).finite_image_of_exp
    intro A _ X hX
    have hx : exp X ∈ normalizer (V.pointLieSpace z) := by
      simpa only [one_smul] using exp_mem_normalizer (hn X hX) 1
    unfold F v
    rw [action_mul,action_mul,← mulVec_mulVec,V.gradingVector_fixed z hx]
  have hv : W.FiniteMonodromyOrbit z v := by
    apply hf.subset
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    refine ⟨(V.transportChange γ).l,mem_matrixClosure _ ⟨γ,rfl⟩,?_⟩
    change F _ = (V.endomorphisms.endomorphisms.transportChange γ).l.mulVec v
    rw [end_transport,end_transport]
  apply (V.gradingVector_persists_iff (Y := whole B.X) (mem_univ z)).mp
  refine ((W.openPatch z z (W.covers z)).and (W.near_constant_hodgeComponent_smooth B.smooth hv 0)).mono
    fun t ht _ => ?_
  exact (piece_iff_component (W.polarized z t ht.1).basis v 0).mpr
    (ht.2.trans ((piece_iff_component (W.polarized z z (W.covers z)).basis v 0).mp (V.gradingVector_piece z)))

theorem pointOrbitRank_eq_iff_monodromy_le :
    V.pointOrbitRank z = V.data.a (whole B.X) ↔
      lieSpace (V.rational_algebraicMonodromy z) ≤ V.pointLieSpace z := by
  constructor
  · intro h
    have hm := V.group_of_max_orbit_smooth B.smooth (Y := whole B.X) (mem_univ z) h
    exact (V.lie_algebraicMonodromy_le B.smooth z).trans (lieSpace_mono
      (V.rational_genericGroup B.smooth z) (V.markedGroup_rational (V.covers z))
      (V.genericGroup_eq_of_max B.smooth hm).le)
  intro h
  exact V.pointOrbitRank_of_monodromy_normalizes z fun A hA T hT =>
    GradingLie.closed_lie (V.markedGroup_rational (V.covers z)) A (h hA) T hT

end
end ZilberPink.Coordinates.Variation
