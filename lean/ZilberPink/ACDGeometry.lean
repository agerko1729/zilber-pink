import ZilberPink.ACDEstimates
import ZilberPink.ACACriterion

/-!
# Transported loci with one-variable limiting weight data

No estimates for particular integral tensors are needed in
the version using a rescaling and its three operator bounds.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Tensor Topology
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n r m k : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {f : M.Points → T} {i : X} {v : Word r m k → ℂ}

theorem logWitnesses_of_weightModel (hv : IntegralVec v)
    (h : ∀ b ∈ closure (f '' (M.value ⁻¹' V.orbitLocus i v)), b ∉ range f →
      ∃ D : V.LogFrameAt (comap (f ∘ M.point) (𝓝 b)), Nonempty (D.WeightModel m k)) :
    V.LogWitnesses f i v := by
  intro b hb hn
  obtain ⟨D,⟨A⟩⟩ := h b hb hn
  exact ⟨D,A.boundedWitness hv (ProjectiveModel.frequently_approach hb)⟩

variable [IrreducibleSpace X] [CompactSpace T] (hs : M.Smooth) (hf : IsInducing f)

include hs hf

theorem closedTransported_of_weightModels
    (h : ∀ b ∈ closure (range f), b ∉ range f → ∀ m k, (m,k) ∈ V.detectorFormats →
      ∃ D : V.LogFrameAt (comap (f ∘ M.point) (𝓝 b)), Nonempty (D.WeightModel m k)) :
    V.ClosedTransported := by
  apply V.closedTransported_of_logWitnesses hs hf
  intro i x hx
  obtain ⟨A,hA⟩ := exists_detector_in_formats V.weight V.label le_rfl (V.polarized i x hx).basis
  refine ⟨A,hA,V.logWitnesses_of_weightModel A.integral fun b hb hn => ?_⟩
  exact h b (closure_mono (image_subset_range _ _) hb) hn _ _ hA

theorem closedTransported_of_rescaled_weights
    (h : ∀ b ∈ closure (range f), b ∉ range f → ∀ m k, (m,k) ∈ V.detectorFormats →
      ∃ (D : V.LogFrameAt (comap (f ∘ M.point) (𝓝 b))) (B : D.WeightData m k) (R : X → Mat r),
        D.RescaledLimit R ∧ B.RescalingBounds R) : V.ClosedTransported := by
  apply V.closedTransported_of_weightModels hs hf
  intro b hb hn m k hk
  obtain ⟨D,B,R,hr,hb⟩ := h b hb hn m k hk
  obtain ⟨A,_⟩ := B.exists_model_of_rescaled hr hb
  exact ⟨D,⟨A⟩⟩

end ZilberPink.Coordinates.Variation
