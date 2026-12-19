import ZilberPink.ABPDescent
import ZilberPink.BoundaryFlags
import ZilberPink.GOCompactExtension

/-!
# Descent of tensor and transport closedness

The hypotheses of closedness on the two bases are equivalent
under a regular surjection. Only the target needs to be smooth.
The map need not be finite or unramified.
-/

namespace ZilberPink.Coordinates

open Set Tensor

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m r d : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}

theorem ProjectiveModel.PlotAnalyticSet.isClosed_points {A : Set X} (h : M.PlotAnalyticSet A)
    (hs : M.SmoothOfDim d) : IsClosed (M.value ⁻¹' A) := by
  apply isOpen_compl_iff.mp
  exact (M.isOpen_points_iff _).mpr fun x hx => h.near_compl hs hx

namespace Variation

variable (V : Variation M r) (hf : N.RegularInCharts M f)

theorem pullback_orbitLocus (i : T) {l k : ℕ} (v : Word r l k → ℂ) :
    (V.pullback hf).orbitLocus i v = f ⁻¹' V.orbitLocus (f i) v := by
  ext t
  rw [mem_preimage, (V.pullback hf).mem_orbitLocus_iff ((V.pullback hf).covers t),
    V.mem_orbitLocus_iff (V.covers (f t))]
  rfl

theorem pullback_closedTensorOrbits (h : V.ClosedTensorOrbits) : (V.pullback hf).ClosedTensorOrbits := by
  intro i x hx l k v hv hn hb
  rw [V.pullback_orbitLocus hf]
  exact (h (f i) (f x) hx l k v hv hn hb).preimage hf.continuous

theorem closedTensorOrbits_of_extension (h : V.HasCompactExtension) : V.ClosedTensorOrbits := by
  obtain ⟨Y,_,_,l,L,W,g,hg,hs,hk,_,_,rfl⟩ := h
  exact W.pullback_closedTensorOrbits hg (W.closedTensorOrbits_of_projective hs.2 hk.projective)

variable (ho : Function.Surjective f) (hs : M.SmoothOfDim d)

include ho hs in
theorem closedTensorOrbits_iff_pullback : V.ClosedTensorOrbits ↔ (V.pullback hf).ClosedTensorOrbits := by
  refine ⟨V.pullback_closedTensorOrbits hf, ?_⟩
  intro h i x hx l k v hv hn hb
  obtain ⟨j,rfl⟩ := ho i
  obtain ⟨y,rfl⟩ := ho x
  apply (hf.isClosed_iff_preimage ho (ProjectiveModel.PlotAnalyticSet.isClosed_points (V.analytic_orbitLocus (f j) hv) hs)).mpr
  rw [← V.pullback_orbitLocus hf]
  exact h j y hx l k v hv hn hb

include ho hs in
theorem closedTransported_iff_pullback : V.ClosedTransported ↔ (V.pullback hf).ClosedTransported := by
  refine ⟨V.pullback_closedTransported hf, ?_⟩
  intro h i x hx
  obtain ⟨j,rfl⟩ := ho i
  obtain ⟨y,rfl⟩ := ho x
  apply (hf.isClosed_iff_preimage ho (ProjectiveModel.PlotAnalyticSet.isClosed_points (V.analytic_transported hx) hs)).mpr
  have he : (V.pullback hf).transported j ((V.pullback hf).markedGroup j y) =
      f ⁻¹' V.transported (f j) (V.markedGroup (f j) (f y)) := by
    ext t
    rw [mem_preimage, (V.pullback hf).mem_transported_iff ((V.pullback hf).covers t),
      V.mem_transported_iff (V.covers (f t))]
    rfl
  rw [← he]
  exact h j y hx

end Variation
end ZilberPink.Coordinates
