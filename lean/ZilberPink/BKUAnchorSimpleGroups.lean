import ZilberPink.BKUAnchorSimpleNormal
import ZilberPink.BKUAnchorSimpleComponent
import ZilberPink.BKUAnchorSimpleZariski

/-!
# A descent criterion using connected algebraic monodromy

Compare the two connected groups in a single fiber via nested
smooth opens. Both are relatively Zariski closed in GL, as are
their complements in their respective algebraic monodromy groups.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

variable {r : ℕ}

namespace RationalGroup

variable {G : Set (Mat r)} (hG : RationalGroup G)
include hG

theorem mul_mem_component {A T : Mat r} (hA : A ∈ connectedComponentIn G 1) (hT : T ∈ connectedComponentIn G 1) :
    A * T ∈ connectedComponentIn G 1 := by
  let S := connectedComponentIn G 1
  have hS : S ⊆ G := connectedComponentIn_subset _ _
  have ho : (1 : Mat r) ∈ S := mem_connectedComponentIn hG.one_mem
  have hc : IsPreconnected ((fun p : Mat r × Mat r => p.1 * p.2) '' (S ×ˢ S)) :=
    (isPreconnected_connectedComponentIn.prod isPreconnected_connectedComponentIn).image _ continuous_mul.continuousOn
  apply hc.subset_connectedComponentIn ⟨(1,1),⟨ho,ho⟩,mul_one _⟩ _ ⟨(A,T),⟨hA,hT⟩,rfl⟩
  rintro _ ⟨p,⟨hp,hq⟩,rfl⟩
  exact hG.mul_mem _ (hS hp) _ (hS hq)

theorem inv_mem_component {A : Mat r} (hA : A ∈ connectedComponentIn G 1) :
    A⁻¹ ∈ connectedComponentIn G 1 := by
  let S := connectedComponentIn G 1
  have hS : S ⊆ G := connectedComponentIn_subset _ _
  have hc : ContinuousOn (fun T : Mat r => T⁻¹) S := by
    intro T hT
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hG.det_ne (hS hT))
  have hp := isPreconnected_connectedComponentIn.image _ hc
  apply hp.subset_connectedComponentIn ⟨1,mem_connectedComponentIn hG.one_mem,inv_one⟩ _ ⟨A,hA,rfl⟩
  rintro _ ⟨T,hT,rfl⟩
  exact hG.inv_mem (hS hT)

end RationalGroup

namespace Variation

variable {B : ModelObj} (V : Variation B.M r)

def connectedMonodromy (z : B.X) : Set (Mat r) := connectedComponentIn (V.algebraicMonodromy z) 1

/-- Witness proper normal inclusion by nested smooth dense pieces.
Conjugation must preserve the smaller connected group as a set. -/
def ProperNormalMonodromyIn (Y Z : Subvariety B.X) : Prop :=
  ∃ (T : SmoothPiece B Z) (R : Subvariety T.B.X), (R : Set T.B.X) = T.val ⁻¹' Y ∧
    T.regular.imageClosure R = Y ∧ ∃ P : SmoothPiece T.B R, ∀ y : P.B.X,
      let W := V.pullback T.regular
      let H := (W.pullback P.regular).connectedMonodromy y
      let G := W.connectedMonodromy (P.val y)
      H ⊂ G ∧ ∀ A ∈ G, (fun C => A * C * A⁻¹) '' H = H

theorem ProperMonodromyIdealIn.connected {V : Variation B.M r} {Y Z : Subvariety B.X}
    (h : V.ProperMonodromyIdealIn Y Z) : V.ProperNormalMonodromyIn Y Z := by
  obtain ⟨T,R,hR,he,P,hP⟩ := h
  let W := V.pullback T.regular
  refine ⟨T,R,hR,he,P,fun y => ?_⟩
  exact ((W.pullback P.regular).rational_algebraicMonodromy y).component_normal_of_ideal
    (W.rational_algebraicMonodromy (P.val y)) (hP y).1 (hP y).2

variable (hb : B.M.StableOverAlgebraics) {Y : Subvariety B.X}

theorem properNormalMonodromyIn_envelope (ha : V.data.a Y < V.data.a (hb.envelope Y)) :
    V.ProperNormalMonodromyIn Y (hb.envelope Y) :=
  (V.properMonodromyIdealIn_envelope hb ha).connected

include hb in
theorem pathSpecial_defined_of_no_properNormalMonodromyIn (hY : Y ∈ V.pathSpecial)
    (hn : ∀ Z : Subvariety B.X, Y < Z → ¬ V.ProperNormalMonodromyIn Y Z) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) :=
  V.pathSpecial_defined_of_no_properMonodromyIdealIn hb hY (fun Z hZ h => hn Z hZ h.connected)

end Variation
end
end ZilberPink.Coordinates
