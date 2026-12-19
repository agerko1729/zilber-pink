import ZilberPink.RelativeLineDiagram
import ZilberPink.RelativeLineLoops
import ZilberPink.MultisectionIndex

/-!
# The map on split fundamental groups

The regular maps of spreads commute with the projections,
sections and fiber inclusions. The parameter map has image
of finite index on fundamental groups.
-/

namespace ZilberPink.Coordinates.RelativeLine.Diagram

open Set Function ProjectiveModel PathCover
noncomputable section

variable {A : ModelObj} {R : A.M.LineRestriction} {x : R.curve.C.X}
  {D : PointedSpread A (R.curve.f x)} (H : Diagram R x D)

def base : H.E.S.M.Loops (H.E.i x) →* D.S.M.Loops (D.i (R.curve.f x)) :=
  FundamentalGroup.mapOfEq H.g.regular.onPoints (congrArg D.S.M.point (H.original x))

def parameters : H.E.T.M.Loops H.E.b →* D.T.M.Loops D.b :=
  FundamentalGroup.mapOfEq H.param.regular.onPoints (congrArg D.T.M.point H.param_center)

theorem base_fiber (a : R.curve.C.M.Loops x) :
    H.base (H.E.fiberLoops a) = D.fiberLoops (R.curve.regular.loops x a) := by
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at h
  subst a
  let z := D.S.M.point (D.i (R.curve.f x))
  change H.base (.fromPath (Path.Homotopic.Quotient.mk (γ.map H.E.regular_i.onPoints.continuous))) = _
  rw [base,FundamentalGroup.mapOfEq_apply]
  exact congrArg (fun p : Path z z => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun t => congrArg D.S.M.point (H.original (R.curve.C.M.value (γ t)))))

theorem base_projection (a : H.E.S.M.Loops (H.E.i x)) :
    D.baseLoops (H.base a) = H.parameters (H.E.baseLoops a) :=
  based_square (f := H.g.regular.onPoints) (g := H.E.regular.onPoints)
    (u := D.regular.onPoints) (v := H.param.regular.onPoints)
    (congrArg D.S.M.point (H.original x)) (congrArg H.E.T.M.point (H.E.p_i x))
    (congrArg D.T.M.point (D.p_i (R.curve.f x))) (congrArg D.T.M.point H.param_center)
    (fun t => congrArg D.T.M.point (H.base_eq (H.E.S.M.value t))) a

theorem base_section (a : H.E.T.M.Loops H.E.b) :
    H.base (H.E.sectionLoops a) = D.sectionLoops (H.parameters a) :=
  based_square (f := H.E.regular_section.onPoints) (g := H.param.regular.onPoints)
    (u := H.g.regular.onPoints) (v := D.regular_section.onPoints)
    (congrArg H.E.S.M.point H.E.center.symm) (congrArg D.T.M.point H.param_center)
    (congrArg D.S.M.point (H.original x)) (congrArg D.S.M.point D.center.symm)
    (fun t => congrArg D.S.M.point (H.section_eq (H.E.T.M.value t))) a

theorem finiteIndex_parameters : H.parameters.range.FiniteIndex :=
  based_finiteIndex H.param.regular.onPoints (congrArg D.T.M.point H.param_center)
    (H.param.regular.finiteIndex_of_denseRange H.dense_param (H.E.T.M.point H.E.b))

theorem finiteIndex_projection : (D.baseLoops.comp H.base).range.FiniteIndex := by
  haveI := H.finiteIndex_parameters
  apply Subgroup.finiteIndex_of_le (H := H.parameters.range)
  rintro _ ⟨a,rfl⟩
  exact ⟨H.E.sectionLoops a,(H.base_projection _).trans (congrArg H.parameters (H.E.split_loops a))⟩

end
end ZilberPink.Coordinates.RelativeLine.Diagram
