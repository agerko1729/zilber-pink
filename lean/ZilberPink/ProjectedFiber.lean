import ZilberPink.AttachedSpread
import ZilberPink.SmoothPiece

/-!
# A dense open of the original fiber in fixed coordinates

The fiber inherits the original projective coordinates. The
nonvanishing test on the product can be carried into a fresh
spread as an auxiliary open condition.
-/

namespace ZilberPink.Coordinates.Spread.Data.Chart

open Set Topology ProjectiveModel
open scoped Topology
noncomputable section

variable {A : ModelObj} {z : A.X} {D : Data A z} (F : D.Chart)

structure Test (_F : D.Chart) where
  p : PrimeChart.Pol (D.baseDim + D.fiberDim)
  nonzero : p ≠ 0
  algebraic : PrimeChart.ArithmeticProjection.Algebraic p

namespace Test

variable {F} (R : F.Test)

def plane := {t : Vec (D.baseDim+D.fiberDim) | MvPolynomial.eval t R.p ≠ 0}

theorem isOpen_plane : IsOpen R.plane := isOpen_ne_fun R.p.continuous_eval continuous_const

def domain := (F.L.obj.M.project F.k F.q ∘ F.L.obj.M.value) ⁻¹' R.plane

def projection : C(R.domain,R.plane) where
  toFun := R.plane.restrictPreimage (F.L.obj.M.project F.k F.q ∘ F.L.obj.M.value)
  continuous_toFun := ((F.L.obj.M.project_localHomeomorph F.k F.q F.sectionAt).continuous.comp
    continuous_subtype_val).subtype_mk _

def U := D.incl ⁻¹' F.totalOpen R.p

theorem isOpen_U : IsOpen R.U := (F.isOpen_totalOpen _).preimage D.incl_regular.continuous

theorem nonempty_U : R.U.Nonempty := by
  have h₁ : PrimeChart.ArithmeticProjection.Algebraic (1 : PrimeChart.Pol D.baseDim) := by
    intro t
    rw [MvPolynomial.coeff_one]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  obtain ⟨x,hx⟩ := F.exists_point R.p 1 R.nonzero R.algebraic one_ne_zero h₁
  obtain ⟨y,hy⟩ := D.range_incl.symm.subset (show F.incl (F.L.obj.M.value x.val) ∈ D.p ⁻¹' {D.b} from hx)
  have ht := ((F.grid_mem R.p 1 (F.L.obj.M.value x.val)).mp x.property).1
  exact ⟨y,show D.incl y ∈ F.totalOpen R.p from hy.symm ▸ ht⟩

def obj : ModelObj := by
  have he : R.U ∩ (whole A.X : Set A.X) = R.U := inter_univ _
  haveI := Subtype.irreducibleSpace (show IsIrreducible R.U from
    he ▸ SmoothPiece.irreducible_open R.isOpen_U (he.symm ▸ R.nonempty_U))
  exact ⟨_,A.n,A.M.restrictOpen R.isOpen_U,A.M.smooth_restrictOpen R.isOpen_U A.smooth⟩

def val : R.obj.X → A.X := Subtype.val

theorem same : R.obj.M.SameCoordinates A.M R.val := A.M.sameCoordinates_restrictOpen R.isOpen_U

def piece : SmoothPiece A (whole A.X) :=
  ⟨R.obj,R.val,R.same.regular,R.same.isEmbedding,R.U,R.isOpen_U,Subtype.range_val.trans (inter_univ _).symm⟩

def incl (x : R.obj.X) : F.L.obj.X :=
  ⟨D.i x.val,x.property.1,D.mem_Y x.val⟩

theorem regular : R.obj.M.RegularInCharts F.L.obj.M R.incl :=
  F.L.regular_of_val (D.i_regular.comp R.same.regular)

def inject : C(R.obj.M.Points,R.domain) where
  toFun x := ⟨R.regular.onPoints x,(R.obj.M.value x).property.2.2⟩
  continuous_toFun := R.regular.onPoints.continuous.subtype_mk _

def toTotal : C(R.domain,D.S.obj.M.Points) :=
  F.same.regular.onPoints.comp ⟨Subtype.val,continuous_subtype_val⟩

def toBase : C(R.domain,D.T.obj.M.Points) := D.p_regular.onPoints.comp R.toTotal

theorem embedding : IsEmbedding R.inject :=
  IsEmbedding.of_comp R.inject.continuous R.toTotal.continuous (D.pointed.embedding_points.comp R.same.isEmbedding_points)

theorem range_inject : range R.inject = R.toBase ⁻¹' {D.T.obj.M.point D.b} := by
  ext t
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  intro ht
  let y := F.L.obj.M.value t.val
  have h : D.p (F.incl y) = D.b := congrArg D.T.obj.M.value ht
  obtain ⟨x,hx⟩ := D.range_incl.symm.subset (show F.incl y ∈ D.p ⁻¹' {D.b} from h)
  have hm : x ∈ R.U := by
    change D.incl x ∈ F.totalOpen R.p
    rw [hx]
    exact ⟨y.property.1,(F.sectionAt y).1,t.property⟩
  let w : R.obj.X := ⟨x,hm⟩
  have he : R.incl w = y := F.L.val_injective (congrArg D.S.val hx)
  exact ⟨R.obj.M.point w,Subtype.ext (congrArg F.L.obj.M.point he)⟩

def auxiliary : AmbientOpen R.obj where
  P := D.P
  U := D.B.M.projectOpen F.k F.q R.p
  isOpen := D.B.M.isOpen_projectOpen _ _ _
  invariant := D.B.M.mapsTo_projectOpen _ _ _ D.stable R.algebraic
  contains x := x.property.2

def read : C(R.auxiliary.region,R.plane) where
  toFun x := ⟨D.B.M.project F.k F.q (D.B.M.value x.val),x.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (D.B.M.project_continuousAt F.k F.q x.property.1).comp_of_eq
      continuous_subtype_val.continuousAt rfl

theorem read_comp : R.read.comp R.auxiliary.embed = R.projection.comp R.inject := rfl

end Test
end
end ZilberPink.Coordinates.Spread.Data.Chart
