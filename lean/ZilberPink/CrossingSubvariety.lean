import ZilberPink.CrossingClassSelection
import ZilberPink.ADHAlgebraicity
import ZilberPink.BoundaryCounts
import ZilberPink.ABPTensor

/-!
# Hodge loci on subvarieties of period dimension at most one

Neither smoothness of the subvariety nor a bound on the period
dimension of the ambient smooth base is required.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Tensor Twist
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.SmoothOfDim d) {Z : Subvariety X} (hp : V.data.p Z ≤ 1)

omit [IrreducibleSpace X] in
private theorem regular_inclusion :
    (M.onSubvariety Z).RegularInCharts M (Subtype.val : ↥(Z : Set X) → X) :=
  (show (M.onSubvariety Z).SameCoordinates M Subtype.val from
    fun x => ⟨1,one_ne_zero,(one_smul ℂ (M.rep x.val)).symm⟩).regular

include hs hp

private theorem isClosed_classCount_on (hw : V.weight = 0) (K l : ℕ) :
    IsClosed {x : ↥(Z : Set X) | l ≤ V.classCount K x.val} := by
  let N := M.onSubvariety Z
  let f : ↥(Z : Set X) → X := Subtype.val
  have hf : N.RegularInCharts M f := regular_inclusion
  let S := {x | l ≤ V.classCount K x}
  have h : N.PlotPrincipal (f ⁻¹' S) := by
    intro a g hg
    exact V.exists_classCount_equation hw hp (hf.preservesPlots hg) (Eventually.of_forall fun t => (g t).property) K l
  have hc := ProjectiveModel.PlotAnalyticSet.isClosed_points (V.analytic_classCount hw K l) hs
  exact h.isClosed (hc.preimage hf.onPoints.continuous) ((V.diskTest_classCount hw K l).preimage hf)

theorem isClosed_inter_selection_one (hw : V.weight = 0) {K : ℕ} (S : Set (V.BoundedClass K))
    (h : ∀ p q, V.ClassStep K p q → p ∈ S → q ∈ S) :
    IsClosed ((Z : Set X) ∩ (BoundedClass.x '' S)) := by
  let N := M.onSubvariety Z
  let f : ↥(Z : Set X) → X := Subtype.val
  have hf : N.RegularInCharts M f := regular_inclusion
  let A := BoundedClass.x '' S
  have hc := ProjectiveModel.PlotAnalyticSet.isClosed_points (V.analytic_class_image hw S h) hs
  have ht : IsClosed (f ⁻¹' A) := by
    apply N.isClosed_of_count_strata (A := f ⁻¹' A) (f := V.classCount K ∘ f) (V.isClosed_classCount_on hs hp hw K)
      (hc.preimage hf.onPoints.continuous)
    intro x
    have hh : ∀ᶠ y in 𝓝 (M.point x.val), V.classCount K (M.value y) = V.classCount K x.val →
        (M.value y ∈ A ↔ x.val ∈ A) :=
      (M.eventually_point_iff _ _).mpr (V.near_selection_iff_of_count hw hs S h x.val)
    exact (N.eventually_point_iff x _).mp ((hf.onPoints.continuous.tendsto (N.point x)).eventually hh)
  have he : (Z : Set X) ∩ A = f '' (f ⁻¹' A) := by
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,fun ⟨y,hy,he⟩ => he ▸ ⟨y.property,hy⟩⟩
  change IsClosed ((Z : Set X) ∩ A)
  rw [he]
  exact Z.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ ht

theorem isClosed_inter_orbitLocus_one {m k : ℕ} {i x : X} {v : Word r m k → ℂ}
    (hx : x ∈ V.patch i) (hv : IntegralVec v) (hb : Balanced V.weight V.label (V.H i x) v) :
    IsClosed ((Z : Set X) ∩ V.orbitLocus i v) := by
  obtain ⟨K,hK⟩ := exists_nat_ge
    (pairing (liftRep m k V.weight (V.Q i)) (proj m k V.weight v) (proj m k V.weight v)).re
  rw [V.orbitLocus_eq_image hv (supported_of_balanced (V.polarized i x hx).basis hb) hK]
  exact (V.tensorVariation m k).isClosed_inter_selection_one hs ((V.period_tensorVariation_le m k Z).trans hp)
    rfl _ (V.step_selected)

theorem isClosed_inter_transported_one {i x : X} (hx : x ∈ V.patch i) :
    IsClosed ((Z : Set X) ∩ V.transported i (V.markedGroup i x)) := by
  obtain ⟨D⟩ := exists_lineDetector (V.markedGroup_rational hx)
  rw [V.transported_eq_orbitLocus hx D]
  exact V.isClosed_inter_orbitLocus_one hs hp hx D.integral (V.balanced_detector hx D)

end ZilberPink.Coordinates.Variation
