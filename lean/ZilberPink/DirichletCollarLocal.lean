import ZilberPink.DirichletCollarTrial
import ZilberPink.DirichletCollarCutoff

/-!
# Local formulas for all cutoff widths in one frame
-/

namespace ZilberPink.Energy.Dirichlet.Trial

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology ComplexOrder Matrix.Norms.Frobenius ContDiff
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {D : Set ℂ} (H : Trial X ρ D) (K : FlatMetric X ρ)

theorem local_boundary (hc : IsClosed D) (he : H.Boundary K) (p : Ω) (hp : X.z p ∈ D) :
    ∀ᶠ y in 𝓝 (X.z p), y ∈ frontier D → H.localForm p y = K.localForm p y := by
  filter_upwards [X.open_z.image_mem_nhds ((H.agrees p hp).and (K.agrees p))] with y hy hw
  obtain ⟨q,⟨hh,hk⟩,rfl⟩ := hy
  exact (hh (hc.frontier_subset hw)).symm.trans ((he q hw).trans hk)

theorem local_extend (p : Ω) (hp : X.z p ∈ D) :
    ∀ᶠ y in 𝓝 (X.z p), ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f) (ha : ∀ z, f z ∈ Icc 0 1)
      (ht : tsupport f ⊆ interior D),
      (H.extend K hf ha ht).baseDensity y = Hermitian.density (blendField f (H.localForm p) (K.localForm p)) y := by
  have hg := eventually_eventually_nhds.mpr ((H.agrees p hp).and (K.agrees p))
  filter_upwards [X.open_z.image_mem_nhds hg] with y hy f hf ha ht
  obtain ⟨q,hq,rfl⟩ := hy
  let M := H.extend K hf ha ht
  rw [FlatMetric.baseDensity_eq]
  apply Hermitian.density_congr
  filter_upwards [X.open_z.image_mem_nhds ((M.agrees q).and hq)] with t h
  obtain ⟨w,⟨hm,hh,hk⟩,rfl⟩ := h
  refine hm.symm.trans ?_
  change blend (f (X.z w)) (H.value w) (K.value w) = blend _ _ _
  by_cases hw : X.z w ∈ D
  · exact congrArg₂ (blend _) (hh hw) hk
  have hzero : f (X.z w) = 0 := image_eq_zero_of_notMem_tsupport fun h' => hw (interior_subset (ht h'))
  simpa [blend,hzero] using hk

variable {δ : ℝ} (hδ : 0 < δ)

def patched : FlatMetric X ρ := H.extend K ((Collar.smooth D hδ).of_le (by simp))
  (Collar.bounds D hδ) (Collar.inside D hδ)

theorem patched_admissible (hc : IsCompact D) : (H.patched K hδ).total D ∈ collarValues K D := by
  refine ⟨_,tsupport (Collar.cutoff D hδ),?_,Collar.inside D hδ,H.extend_outside K _ _ _,rfl⟩
  exact hc.of_isClosed_subset (isClosed_tsupport _) ((Collar.inside D hδ).trans interior_subset)

theorem patched_eq {z : ℂ} (hz : z ∈ X.base) (hd : 4 * δ < Collar.depth D z) :
    (H.patched K hδ).baseDensity z = H.baseDensity z :=
  H.extend_density K _ _ _ hz (Collar.inner D hδ hd)

include K in
theorem baseDensity_eq (hc : IsCompact D) (p : Ω) (hp : X.z p ∈ interior D) :
    H.baseDensity (X.z p) = Hermitian.density (H.localForm p) (X.z p) := by
  have hu := Collar.depth_pos hc hp
  let δ := Collar.depth D (X.z p) / 8
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 4*δ < Collar.depth D (X.z p) := by unfold δ; linarith only [hu]
  rw [← H.patched_eq K hδ (X.proj p).property he,FlatMetric.baseDensity_eq]
  apply Hermitian.density_congr
  filter_upwards [Collar.inner D hδ he] with z hz
  change blend (Collar.cutoff D hδ z) _ _ = _
  simp [blend,hz]

end
end ZilberPink.Energy.Dirichlet.Trial
