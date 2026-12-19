import ZilberPink.OpenEmbeddingLoops
import ZilberPink.SpreadRestriction

/-!
# The three fundamental groups of a pointed spread

The section splits projection on based fundamental groups.
Vertical representatives identify its kernel with the image
of the original fiber group.
-/

namespace ZilberPink.Coordinates.PointedSpread

open Set PathCover Function Path.Homotopic.Quotient
noncomputable section

variable {A : ModelObj} {z : A.X} (D : PointedSpread A z)

def fiberLoops : FundamentalGroup A.M.Points (A.M.point z) →*
    FundamentalGroup D.S.M.Points (D.S.M.point (D.i z)) :=
  FundamentalGroup.map D.regular_i.onPoints (A.M.point z)

def baseLoops : FundamentalGroup D.S.M.Points (D.S.M.point (D.i z)) →*
    FundamentalGroup D.T.M.Points (D.T.M.point D.b) :=
  FundamentalGroup.mapOfEq D.regular.onPoints (congrArg D.T.M.point (D.p_i z))

def sectionLoops : FundamentalGroup D.T.M.Points (D.T.M.point D.b) →*
    FundamentalGroup D.S.M.Points (D.S.M.point (D.i z)) :=
  FundamentalGroup.mapOfEq D.regular_section.onPoints (congrArg D.S.M.point D.center.symm)

theorem split_loops : RightInverse D.sectionLoops D.baseLoops := by
  intro u
  obtain ⟨γ,hγ⟩ := mk_surjective u.toPath
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = u := hγ
  rw [← he,sectionLoops,baseLoops,FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
  refine congrArg (fun p : Path (D.T.M.point D.b) (D.T.M.point D.b) => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun t => ?_))
  exact congrArg D.T.M.point (D.section_eq (D.T.M.value (γ t)))

theorem fiberLoops_le : D.fiberLoops.range ≤ D.baseLoops.ker := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨γ,hγ⟩ := mk_surjective u.toPath
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = u := hγ
  rw [← he]
  change D.baseLoops (.fromPath (Path.Homotopic.Quotient.mk (γ.map D.regular_i.onPoints.continuous))) = 1
  rw [baseLoops,FundamentalGroup.mapOfEq_apply]
  refine congrArg (fun p : Path (D.T.M.point D.b) (D.T.M.point D.b) => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (show _ = Path.refl _ from Path.ext (funext fun t => ?_))
  exact congrArg D.T.M.point (D.p_i (A.M.value (γ t)))

private theorem null_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X,Y)}
    {x : X} {y : Y} {γ : Path x x} (he : f x = y)
    (h : FundamentalGroup.mapOfEq f he (.fromPath (Path.Homotopic.Quotient.mk γ)) = 1) :
    Path.Homotopic.Quotient.mk (γ.map f.continuous) = Path.Homotopic.Quotient.refl (f x) := by
  subst y
  rw [FundamentalGroup.mapOfEq_apply] at h
  exact h

theorem exact_loops (h : LoopExactAt D.regular.onPoints (D.S.M.point (D.i z))) :
    D.fiberLoops.range = D.baseLoops.ker := by
  refine le_antisymm D.fiberLoops_le fun u hu => ?_
  obtain ⟨γ,hγ⟩ := mk_surjective u.toPath
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = u := hγ
  rw [← he] at hu
  obtain ⟨δ,hδ,hd⟩ := h γ (null_map _ hu)
  have hv : ∀ t, δ t ∈ range D.regular_i.onPoints := by
    intro t
    have ht : D.p (D.S.M.value (δ t)) = D.b := (congrArg D.T.M.value (hδ t)).trans (D.p_i z)
    obtain ⟨a,ha⟩ := D.fiber.symm.subset (show D.S.M.value (δ t) ∈ D.p ⁻¹' {D.b} from ht)
    exact ⟨A.M.point a,congrArg D.S.M.point ha⟩
  obtain ⟨p,hp⟩ := lift_loop_embedding D.embedding_points (A.M.point z) δ hv
  refine ⟨.fromPath (Path.Homotopic.Quotient.mk p),?_⟩
  change Path.Homotopic.Quotient.mk (p.map D.regular_i.onPoints.continuous) = u.toPath
  rw [hp]
  exact hd.trans hγ

end
end ZilberPink.Coordinates.PointedSpread
