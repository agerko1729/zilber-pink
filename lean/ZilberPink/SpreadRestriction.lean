import ZilberPink.PointedSpread
import ZilberPink.OpenLoopExact
import ZilberPink.AACSmooth

/-!
# From a parameter open to the whole pointed spread

A section corrects the projected class after passing to
a dense open. The original fiber is path connected.
-/

namespace ZilberPink.Coordinates.PointedSpread

open Set PathCover Topology Function
open scoped Topology
noncomputable section

variable {A : ModelObj} {z : A.X} (D : PointedSpread A z)

theorem p_i (y : A.X) : D.p (D.i y) = D.b := D.fiber.subset (mem_range_self y)

theorem embedding_points : IsEmbedding D.regular_i.onPoints := by
  apply IsEmbedding.of_comp D.regular_i.onPoints.continuous D.regular_ambient.onPoints.continuous
  rw [show D.regular_ambient.onPoints ∘ D.regular_i.onPoints = A.regular_intoAmbient.onPoints
    from funext fun y => congrArg A.ambient.M.point (D.recover (A.M.value y))]
  exact A.intoAmbient_coordinates.isEmbedding_points

variable (U : Set D.T.X)

abbrev baseRegion := D.T.M.value ⁻¹' U

abbrev overRegion := D.S.M.value ⁻¹' (D.p ⁻¹' U)

def projection : C(D.overRegion U,D.baseRegion U) where
  toFun t := ⟨D.regular.onPoints t.val,t.property⟩
  continuous_toFun := (D.regular.onPoints.continuous.comp continuous_subtype_val).subtype_mk _

def liftSection : C(D.baseRegion U,D.overRegion U) where
  toFun t := ⟨D.regular_section.onPoints t.val,show D.p (D.s (D.T.M.value t.val)) ∈ U by
    rw [D.section_eq]; exact t.property⟩
  continuous_toFun := (D.regular_section.onPoints.continuous.comp continuous_subtype_val).subtype_mk _

def liftFiber (hb : D.b ∈ U) : C(A.M.Points,D.overRegion U) where
  toFun t := ⟨D.regular_i.onPoints t,show D.p (D.i (A.M.value t)) ∈ U by rwa [D.p_i]⟩
  continuous_toFun := D.regular_i.onPoints.continuous.subtype_mk _

theorem loopExact_of_open (ho : IsOpen U) (x : D.overRegion U) (hx : D.p (D.S.M.value x.val) = D.b)
    (h : LoopExactAt (D.projection U) x) :
    LoopExactAt D.regular.onPoints (D.S.M.point (D.i z)) := by
  have hb : D.b ∈ U := hx ▸ x.property
  let f := D.liftFiber U hb
  let g := D.projection U
  have ht : ∀ y, g (f y) = g x :=
    fun y => Subtype.ext (congrArg D.T.M.point ((D.p_i (A.M.value y)).trans hx.symm))
  obtain ⟨u,hu⟩ := D.fiber.symm.subset (show D.S.M.value x.val ∈ D.p ⁻¹' {D.b} from hx)
  have he : f (A.M.point u) = x := Subtype.ext (congrArg D.S.M.point hu)
  haveI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point u) (A.M.point z)
  let w := f (A.M.point z)
  have hl : LoopExactAt g w := h.transfer ((γ.map f.continuous).cast he.symm rfl) (fun t => ht (γ t))
  have hr := D.S.M.open_fundamental_surjective (ho.preimage D.regular.continuous) D.S.smooth w
  apply hl.extend_section (q := D.regular.onPoints) hr
    ⟨Subtype.val,continuous_subtype_val⟩ (D.liftSection U) D.regular_section.onPoints
  · exact fun _ => rfl
  · exact fun t => Subtype.ext (congrArg D.T.M.point (D.section_eq (D.T.M.value t.val)))
  · exact fun _ => rfl
  · exact Subtype.ext (congrArg D.S.M.point (D.center.trans (congrArg D.s (D.p_i z).symm)))

end
end ZilberPink.Coordinates.PointedSpread
