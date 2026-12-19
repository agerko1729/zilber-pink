import ZilberPink.RelativeLineTube
import ZilberPink.RelativeLineLoops
import ZilberPink.SpreadCompletion

/-!
# Injectivity on the distinguished curve group

The inclusion of the original curve into its spread maps
to the inclusion of a marked punctured plane, composed
with the original covering. Both induce injections on
fundamental groups.
-/

namespace ZilberPink.Coordinates.RelativeLine.Diagram

open Set Function ProjectiveModel PathCover
noncomputable section

variable {A : ModelObj} {R : A.M.LineRestriction} {x : R.curve.C.X}
  {D : PointedSpread A (R.curve.f x)} (H : Diagram R x D)

def e : (AffineLine.model R.curve.P).Loops (R.curve.proj.f x) ≃* (H.family.X (H.E.T.M.point H.E.b)).G :=
  basedEquiv H.fiberPlane H.plane_center

def plane : H.E.S.M.Loops (H.E.i x) →* FundamentalGroup H.family.Tube (H.family.mark (H.E.T.M.point H.E.b)) :=
  FundamentalGroup.mapOfEq H.tube H.tube_center

theorem plane_fiber (a : R.curve.C.M.Loops x) : H.plane (H.E.fiberLoops a) =
    H.family.vertical (H.E.T.M.point H.E.b) (H.e (R.curve.proj.regular.loops x a)) := by
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at h
  subst a
  let b := H.E.T.M.point H.E.b
  let m : C((AffineLine.model R.curve.P).Points,punctured (H.family.X b).P) := ⟨H.fiberPlane,H.fiberPlane.continuous⟩
  have hm : m ((AffineLine.model R.curve.P).point (R.curve.proj.f x)) = (H.family.X b).w := H.plane_center
  change FundamentalGroup.mapOfEq H.tube H.tube_center
    (.fromPath (Path.Homotopic.Quotient.mk (γ.map H.E.regular_i.onPoints.continuous))) =
    FundamentalGroup.map (H.family.inclusion b) (H.family.X b).w
      (FundamentalGroup.mapOfEq m hm (.fromPath (Path.Homotopic.Quotient.mk (γ.map R.curve.proj.regular.onPoints.continuous))))
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
  exact congrArg (fun p : Path (H.family.mark b) (H.family.mark b) => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun t => H.tube_fiber (γ t)))

theorem plane_projection (a : H.E.S.M.Loops (H.E.i x)) :
    H.family.projLoops (H.E.T.M.point H.E.b) (H.plane a) = H.E.baseLoops a := by
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at h
  subst a
  rw [plane,PointedSpread.baseLoops,FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
  rfl

theorem plane_section (a : H.E.T.M.Loops H.E.b) :
    H.plane (H.E.sectionLoops a) = H.family.sectionLoops (H.E.T.M.point H.E.b) a := by
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at h
  subst a
  let b := H.E.T.M.point H.E.b
  rw [plane,PointedSpread.sectionLoops,FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
  exact congrArg (fun p : Path (H.family.mark b) (H.family.mark b) => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun t => H.tube_section (γ t)))

theorem faithful : Injective H.E.fiberLoops := by
  intro a b hab
  apply loops_injective_cover R.curve.proj.cover (R.curve.C.M.point x)
  apply H.e.injective
  apply H.family.injective_vertical (H.E.T.M.point H.E.b)
  exact (H.plane_fiber a).symm.trans ((congrArg H.plane hab).trans (H.plane_fiber b))

def spread : FaithfulSpread R.curve.C x := ⟨H.E,H.exact_loops,H.faithful⟩

end
end ZilberPink.Coordinates.RelativeLine.Diagram
