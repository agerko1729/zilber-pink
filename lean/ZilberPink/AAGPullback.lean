import ZilberPink.AAANormalization
import ZilberPink.AAGLine
import ZilberPink.AAGOpenClosed
import ZilberPink.YPLine

/-!
# A locally closed inverse image of the affine line

Both the inclusion and the parameter map are regular. In the
classical topology the square is a pullback of coverings.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology

noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection d) (L : AffineSlice F.p)

def parameter : Pol n := MvPolynomial.bind₁ F.equations L.param

def constraint (i : Fin d) : Pol n :=
  F.equations i - (MvPolynomial.C (L.offset i) + F.parameter L * MvPolynomial.C (L.velocity i))

def cut : Set X := ⋂ i, {x | M.rep x F.j ≠ 0 → MvPolynomial.eval (M.chart F.j x) (F.constraint L i) = 0}

theorem closed_cut : IsClosed (F.cut L) := isClosed_iInter fun _ => M.isClosed_chart_equation _ _

abbrev slice := F.U ∩ F.cut L

def model : ProjectiveModel (F.slice L) n := M.onOpenClosed F.openU (F.closed_cut L)

theorem coordinates : (F.model L).SameCoordinates M Subtype.val :=
  M.sameCoordinates_onOpenClosed F.openU (F.closed_cut L)

abbrev region := M.value ⁻¹' F.U

def valueAt (u : F.region) := MvPolynomial.eval (M.chart F.j (M.value u.val)) (F.parameter L)

theorem valueAt_eq (u : F.region) : F.valueAt L u = MvPolynomial.eval (F.proj u).val L.param :=
  (MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) _ F.equations L.param).trans
    (congrArg (fun v => MvPolynomial.eval v L.param) (funext (F.eval_proj u)).symm)

theorem constraint_iff (v : Vec n) (i : Fin d) : MvPolynomial.eval v (F.constraint L i) = 0 ↔
    MvPolynomial.eval v (F.equations i) = L.vector (MvPolynomial.eval v (F.parameter L)) i := by
  simp only [constraint,map_sub,map_add,map_mul,MvPolynomial.eval_C,sub_eq_zero,AffineSlice.vector,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem cut_iff (u : F.region) : M.value u.val ∈ F.cut L ↔ (F.proj u).val = L.vector (F.valueAt L u) := by
  constructor
  · intro h
    exact funext fun i => (F.eval_proj u i).trans
      ((F.constraint_iff L _ i).mp (mem_iInter.mp h i (F.coord_ne _ u.property)))
  intro h
  exact mem_iInter.mpr fun i _ => (F.constraint_iff L _ i).mpr ((F.eval_proj u i).symm.trans (congrFun h i))

def into : C((F.model L).Points, F.region) where
  toFun u := ⟨(F.coordinates L).regular.onPoints u, ((F.model L).value u).property.1⟩
  continuous_toFun := (F.coordinates L).regular.onPoints.continuous.subtype_mk _

theorem embedding : IsEmbedding (F.into L) :=
  IsEmbedding.of_comp (F.into L).continuous continuous_subtype_val (F.coordinates L).isEmbedding_points

theorem on_line (u : (F.model L).Points) :
    (F.proj (F.into L u)).val = L.vector (F.valueAt L (F.into L u)) :=
  (F.cut_iff L _).mp ((F.model L).value u).property.2

def down (u : (F.model L).Points) : punctured L.P :=
  ⟨F.valueAt L (F.into L u), L.valid _ (by
    change MvPolynomial.eval (L.vector _) F.p ≠ 0
    rw [← F.on_line L u]
    exact (F.proj (F.into L u)).property)⟩

theorem square (u : (F.model L).Points) : F.proj (F.into L u) = L.inc (F.down L u) :=
  Subtype.ext ((F.on_line L u).trans (L.formula (F.down L u)).symm)

theorem range_into : range (F.into L) = F.proj ⁻¹' range L.inc := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨F.down L v,(F.square L v).symm⟩
  rintro ⟨z,hz⟩
  have he : M.value u.val ∈ F.cut L := by
    rw [F.cut_iff,F.valueAt_eq,← hz,L.inverse]
    exact L.formula z
  exact ⟨(F.model L).point ⟨M.value u.val,u.property,he⟩,rfl⟩

theorem down_cover : IsCoveringMap (F.down L) :=
  covering_restriction F.cover (F.embedding L) L.embedding (F.square L) (F.range_into L)

theorem down_onto : Surjective (F.down L) := by
  intro w
  obtain ⟨u,hu⟩ := F.onto (L.inc w)
  obtain ⟨v,hv⟩ := (F.range_into L).symm.subset (show u ∈ F.proj ⁻¹' range L.inc from ⟨w,hu.symm⟩)
  exact ⟨v,L.embedding.injective ((F.square L v).symm.trans ((congrArg F.proj hv).trans hu))⟩

theorem down_finite (w : punctured L.P) : ((F.down L) ⁻¹' {w}).Finite := by
  apply ((F.finite (L.inc w)).preimage (F.embedding L).injective.injOn).subset
  intro v hv
  exact (F.square L v).trans (congrArg L.inc hv)

def curveMap (y : F.slice L) : AffineLine.Space L.P :=
  let w := F.down L ((F.model L).point y)
  AffineLine.of w.val w.property

theorem parameter_eq (y : F.slice L) :
    MvPolynomial.eval ((F.model L).chart F.j y) (F.parameter L) = AffineLine.coord (F.curveMap L y) := rfl

theorem regular_curveMap : (F.model L).RegularInCharts (AffineLine.model L.P) (F.curveMap L) := by
  intro x
  refine ⟨univ,F.j,0,![1,F.parameter L],fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ?_⟩
  refine ⟨F.coord_ne _ y.property.1, by simp,fun i => ?_⟩
  fin_cases i <;> simp [F.parameter_eq]

theorem points_curveMap : ⇑(F.regular_curveMap L).onPoints = AffineLine.classicalLine L.P ∘ F.down L := rfl

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
