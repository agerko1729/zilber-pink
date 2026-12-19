import ZilberPink.BFTransfer
import ZilberPink.AALArithmeticCurve

/-!
# Compact parameters for arithmetic tests on powers

Embed the entire original parameterized power by its projective
coordinates and retain each slot. The graph is locally closed.
Taking its closure preserves the arithmetic condition on the input.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set Topology WeightedVariation

theorem power_compact (D B : ModelObj) (hD : D.M.ClassicallyCompact) (hB : B.M.ClassicallyCompact) (i : ℕ) :
    (D.power B i).M.ClassicallyCompact := by
  induction i with
  | zero => exact hD
  | succ i ih => exact (D.power B i).M.classicallyCompact_segre B.M ih hB

variable {w : ℤ}

private theorem finite_pullback_of_embedding {S D : ModelObj} {f : S.X → D.X}
    (hf : S.M.RegularInCharts D.M f) (he : IsEmbedding f) (hl : IsLocallyClosed (range f))
    (U : WeightedVariation D.M w) {A : Set S.X} (hA : IsClosed A)
    (h : (optima U.V.data.e (inside (closure (f '' A)))).Finite) :
    (optima (pullback hf U).V.data.e (inside A)).Finite := by
  let d := D.label U.V.data.e
  have hg : (optima d (Graph.loci (closure (f '' A)))).Finite := by
    rw [← D.image_inside, optima_on_image]
    have hd : d ∘ D.sets = U.V.data.e := funext fun Z => D.label_apply _ Z
    rw [hd]
    exact h.image _
  have hu := Graph.finite_optima he hl hA hg
  have hd : d ∘ Graph.embedding he = (pullback hf U).V.data.e := by
    funext Z
    change D.label U.V.data.e (hf.imageClosure Z : Set D.X) = _
    rw [D.label_apply]
    change U.V.data.a (hf.imageClosure Z) - sdim (hf.imageClosure Z) =
      (U.V.pullback hf).data.a Z - sdim Z
    rw [(U.V.pullback_ranks hf D.smooth Z).2, hf.sdim_imageClosure_eq_of_injOn Z he.injective.injOn]
  rwa [hd] at hu

variable (B : ModelObj) (W : WeightedVariation B.M w) (hB : B.M.StableOverAlgebraics)

include hB in
theorem arithmeticJointFinite_iff_ambient :
    B.ArithmeticJointFinite W ↔ ∀ (S : ModelObj) (i : ℕ) (A : Set (S.ambient.power B i).X),
      Chow.DefinedOverAlgebraics (S.ambient.power B i).M.chow A →
        (optima (S.ambient.joint B W i).V.data.e (inside A)).Finite := by
  refine ⟨fun h S => h S.ambient S.ambient_stable,?_⟩
  intro h D hD i A hA
  let S := D.power B i
  let f := D.slot B i
  let hf := D.slot_regular B i
  let u := S.powerMap S.ambient B S.intoAmbient f
  have hS := D.power_stable B hD hB i
  have hT := S.ambient.power_stable B S.ambient_stable hB i
  have hc : IsClosed A := S.M.isClosed_of_described
    (Chow.described_of_definedOverAlgebraics (S.M.coordinates_pos (Classical.arbitrary S.X)) hA)
  have ha : Chow.DefinedOverAlgebraics (S.ambient.power B i).M.chow (closure (u '' A)) := by
    apply (hT.definedOverAlgebraics_iff_invariant isClosed_closure).mpr
    intro σ
    have hj : hT.act σ ∘ u = u ∘ hS.act σ := funext fun x =>
      (S.powerMap_act S.ambient B hS S.ambient_stable hB σ
        (S.intoAmbient_coordinates.act_eq hS S.ambient_stable σ) (D.slot_act B hD hB i σ) x).symm
    rw [(hT.act σ).image_closure,← image_comp,hj,image_comp,hS.image_eq_of_definedOverAlgebraics hA σ]
  obtain ⟨he,hl⟩ := S.embedding_ambient_powerMap B hf
  have ht := finite_pullback_of_embedding (S.regular_powerMap S.ambient B S.regular_intoAmbient hf)
    he hl (S.ambient.joint B W i) hc (h S i _ ha)
  rw [S.pullback_joint_powerMap S.ambient B W S.regular_intoAmbient hf,List.ofFn_eq_map] at ht
  exact ht

include hB in
theorem arithmeticJointFinite_iff_compact_parameter :
    B.ArithmeticJointFinite W ↔ ∀ (D : ModelObj), D.M.StableOverAlgebraics → D.M.ClassicallyCompact →
      ∀ (i : ℕ) (A : Set (D.power B i).X), Chow.DefinedOverAlgebraics (D.power B i).M.chow A →
        (optima (D.joint B W i).V.data.e (inside A)).Finite := by
  refine ⟨fun h D hD _ => h D hD,fun h => (B.arithmeticJointFinite_iff_ambient W hB).mpr ?_⟩
  exact fun S => h S.ambient S.ambient_stable S.ambient_projective.classicallyCompact

end ZilberPink.Coordinates.ModelObj
