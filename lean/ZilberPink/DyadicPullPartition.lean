import ZilberPink.DyadicPullBelyi
import ZilberPink.PrimitiveMotionOmission
import ZilberPink.PrimitiveMotionIrreducible

/-! Dyadic Hodge returns pass from complementary rational adjoint systems to the original integral system. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Fuchsian Arithmetic

variable {P : Finset ℂ} {x : Space P} {r s : ℕ}
  (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hx : IsAlgebraic ℚ (planePoint x).val)
  {V : Variation (model P) r} {W : Variation (model P) s}

theorem stable_iff_hodgeReturns (U : Variation (model P) r) :
    Stable (character U (planePoint x)) ↔ HodgeReturns hp hx U :=
  (stable_character_iff U (planePoint x) hp hx).trans (finite_traceOrbit_iff_hodgeReturns hp hx U)

theorem hodgeReturns_iff_of_equalLoopTraces (he : V.EqualLoopTraces W) :
    HodgeReturns hp hx V ↔ HodgeReturns hp hx W := by
  rw [←stable_iff_hodgeReturns,character_eq V he,stable_iff_hodgeReturns]

theorem character_sum (hw : V.weight = W.weight) (z : Space P) :
    character (V.directSum W hw) (planePoint z) = character V (planePoint z) + character W (planePoint z) := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  apply funext
  refine Trace.completed_ext (continuous_character _ _) ((continuous_character _ _).add (continuous_character _ _)) ?_
  intro g
  apply f.injective
  obtain ⟨a,rfl⟩ := (planeLoops_bijective z).2 g
  rw [Pi.add_apply,map_add,character_eta,character_eta,character_eta,planeLoops_matrix,planeLoops_matrix,
    planeLoops_matrix,V.directSum_pi (A:=ClosedFamily.plane P) W hw a,HodgeSum.trace_block]

theorem hodgeReturns_sum (hw : V.weight = W.weight) (hV : HodgeReturns hp hx V) (hW : HodgeReturns hp hx W) :
    HodgeReturns hp hx (V.directSum W hw) := by
  rw [←stable_iff_hodgeReturns] at hV hW ⊢
  rw [character_sum]
  filter_upwards [hV,hW] with g hv h' σ h a
  exact congrArg₂ (· + ·) (hv σ h a) (h' σ h a)

theorem hodgeReturns_of_partition (D : V.LiePartition (A:=ClosedFamily.plane P) x)
    (h₁ : HodgeReturns hp hx D.first.variation) (h₂ : HodgeReturns hp hx D.second.variation) :
    HodgeReturns hp hx V := by
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth (smooth P) x
  have he : D.s + D.t = M.s := D.ranks.trans M.rank_eq.symm
  have hu := M.loopInclusion_sum (A:=ClosedFamily.plane P) D.first D.second D.full
  apply (hodgeReturns_moving_iff hp hx M).mp
  exact (hodgeReturns_iff_of_equalLoopTraces hp hx (hu.equalLoopTraces_of_rank he)).mp
    (hodgeReturns_sum hp hx (V:=D.first.variation) (W:=D.second.variation) rfl h₁ h₂)

end
end ZilberPink.RiemannCover
