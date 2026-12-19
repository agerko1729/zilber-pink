import ZilberPink.AffinePrincipalModel
import ZilberPink.AAGPullback

/-!
# A projection to a principal open as a regular finite covering
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CoverProjection

open MvPolynomial
variable {A : ModelObj} {d : ℕ} (G : A.M.CoverProjection d)

def sourceModel : ModelObj :=
  letI := A.irreducible_openPart G.openU G.nonempty
  A.openPart G.openU

abbrev targetModel := AffinePrincipal.obj G.p G.ne_zero

def liftPoint (x : G.sourceModel.X) : G.region := ⟨A.M.point x.val,x.property⟩

theorem liftPoint_injective : Injective G.liftPoint := fun _ _ h =>
  Subtype.ext (congrArg (fun x : G.region => A.M.value x.val) h)

def project : G.sourceModel.X → G.targetModel.X :=
  fun x => AffinePrincipal.into G.p (G.proj (G.liftPoint x))

theorem project_regular : G.sourceModel.M.RegularInCharts G.targetModel.M G.project := by
  intro x
  refine ⟨univ,G.j,(0 : Fin (d+1)),Fin.cons 1 G.equations,fun _ => 1,isOpen_univ,mem_univ _,fun y _ =>
    ⟨G.coord_ne y.val y.property,AffinePrincipal.nonzero G.p _,fun k => ?_⟩⟩
  simp only [map_one,one_ne_zero,ne_eq,not_false_eq_true,true_and,div_one]
  change (AffinePrincipal.model G.p).chart 0 (AffinePrincipal.into G.p (G.proj (G.liftPoint y))) k =
    MvPolynomial.eval (A.M.chart G.j y.val) ((Fin.cons 1 G.equations : Fin (d+1) → PrimeChart.Pol A.n) k)
  rw [AffinePrincipal.chart_into]
  refine Fin.cases ?_ (fun i => ?_) k
  · simp
  exact G.eval_proj (G.liftPoint y) i

theorem project_surjective : Surjective G.project := by
  intro y
  obtain ⟨z,hz⟩ := G.onto (AffinePrincipal.back G.p y)
  refine ⟨⟨A.M.value z.val,z.property⟩,?_⟩
  exact (congrArg (AffinePrincipal.into G.p) hz).trans (AffinePrincipal.into_back G.p y)

theorem project_finite (y : G.targetModel.X) : (G.project ⁻¹' {y}).Finite := by
  refine ((G.finite (AffinePrincipal.back G.p y)).preimage G.liftPoint_injective.injOn).subset fun x h => ?_
  exact (AffinePrincipal.back_into G.p _).symm.trans (congrArg (AffinePrincipal.back G.p) h)

def regionPoints : G.sourceModel.M.Points ≃ₜ G.region where
  toFun x := G.liftPoint (G.sourceModel.M.value x)
  invFun y := G.sourceModel.M.point ⟨A.M.value y.val,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (A.M.sameCoordinates_restrictOpen G.openU).regular.onPoints.continuous.subtype_mk _
  continuous_invFun := by
    apply (A.M.sameCoordinates_restrictOpen G.openU).isEmbedding_points.isInducing.continuous_iff.mpr
    exact continuous_subtype_val

theorem project_cover : IsCoveringMap G.project_regular.onPoints :=
  (G.cover.comp_homeomorph G.regionPoints).homeomorph_comp (AffinePrincipal.points G.p)

end ProjectiveModel.CoverProjection
end
end ZilberPink.Coordinates
