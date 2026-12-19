import ZilberPink.ProjectedFiber
import ZilberPink.CoverFiberInjection

/-!
# Detecting fiber loops in auxiliary coordinates

A faithful map on fiber fundamental groups can be kept
throughout a new arithmetic spread by adjoining its original
parameter. The new section can pass through any chosen point
of the open fiber.
-/

namespace ZilberPink.Coordinates

open Set Topology Filter Function PathCover
open scoped Topology
noncomputable section

structure FaithfulSpread (A : ModelObj) (z : A.X) extends PointedSpread A z where
  exact_loops : toPointedSpread.fiberLoops.range = toPointedSpread.baseLoops.ker
  faithful : Injective toPointedSpread.fiberLoops

namespace Spread.Data.Chart.Test

variable {A : ModelObj} {z : A.X} {D : Spread.Data A z} {F : D.Chart} (R : F.Test)

def baseFiber := {v : R.plane | HodgeSum.left v.val = D.T.obj.M.project F.i F.u D.b}

theorem split (x : R.domain) :
    HodgeSum.left (R.projection x).val = D.T.obj.M.project F.i F.u (D.T.obj.M.value (R.toBase x)) :=
  (F.split (F.L.obj.M.value x.val)).2

theorem exists_faithful (hc : IsCoveringMap R.projection)
    (hi : ∀ x : R.baseFiber, Injective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(R.baseFiber,R.plane)) x))
    (a : R.obj.X) : Nonempty (FaithfulSpread R.obj a) := by
  let b := D.T.obj.M.point D.b
  have hmem (x : R.domain) (hx : R.toBase x = b) : R.projection x ∈ R.baseFiber := by
    change HodgeSum.left (R.projection x).val = _
    rw [R.split,hx]
    rfl
  have ho (x : R.domain) (hx : R.toBase x = b) :
      ∀ᶠ y in 𝓝 x, R.projection y ∈ R.baseFiber → R.toBase y = b := by
    have ht : Tendsto R.toBase (𝓝 x) (𝓝 b) := hx ▸ R.toBase.continuous.tendsto x
    exact (ht.eventually (D.T.obj.M.project_isolated F.i F.u F.section_base)).mono fun y hy he =>
      hy ((R.split y).symm.trans he)
  have hj := loops_injective_projected R.projection R.inject R.toBase R.baseFiber b hc R.embedding
    R.range_inject hmem ho hi (R.obj.M.point a)
  rw [← R.read_comp,loops_comp] at hj
  have h : Injective (FundamentalGroup.map R.auxiliary.embed (R.obj.M.point a)) :=
    fun _ _ he => hj (congrArg (FundamentalGroup.map R.read _) he)
  obtain ⟨P,hP,hp⟩ := R.auxiliary.exists_faithful h
  exact ⟨⟨P,hP,hp⟩⟩

end Spread.Data.Chart.Test
end
end ZilberPink.Coordinates
