import ZilberPink.DirichletCollarBound
import ZilberPink.DirichletCollarTrial
import ZilberPink.DirichletCollarCutoff

/-!
# Approximation of a Dirichlet competitor by global metrics
-/

/-!
## Local formulas for all cutoff widths in one frame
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

/-! ## Passing to the collar limit -/

namespace ZilberPink.Energy.Dirichlet.Trial

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {D : Set ℂ} {H : Trial X ρ D} {K : FlatMetric X ρ}
    (hc : IsCompact D) (hs : D ⊆ X.base) (hb : H.Boundary K)

include hc hs hb in
theorem patched_bound :
    ∃ B : ℝ, ∀ z ∈ D, ∀ (δ : ℝ) (hδ : 0 < δ), (H.patched K hδ).baseDensity z ≤ B := by
  let f := fun (δ : Ioi (0:ℝ)) => (H.patched K δ.property).baseDensity
  suffices ∃ B : ℝ, ∀ z ∈ D, ∀ δ, f δ z ≤ B by
    obtain ⟨B,hB⟩ := this
    exact ⟨B,fun z hz δ hd => hB z hz ⟨δ,hd⟩⟩
  apply Collar.bounded_of_local hc
  intro z hz
  obtain ⟨p,hp⟩ := X.onto ⟨z,hs hz⟩
  have he : X.z p = z := congrArg Subtype.val hp
  subst z
  obtain ⟨B,hB⟩ := Collar.bound_density hc (H.smooth p hz) (local_smooth K p)
    (H.local_pos p hz) (K.local_pos p) (H.local_boundary K hc.isClosed hb p hz)
  refine ⟨B,?_⟩
  filter_upwards [H.local_extend K p hz,hB] with y hy hy' hw δ
  unfold f patched
  rw [hy]
  exact hy' hw δ δ.property

theorem interior_ae (hc : IsCompact D) (hn : volume (frontier D) = 0) :
    ∀ᵐ z ∂volume.restrict D, z ∈ interior D := by
  have hh : ∀ᵐ z : ℂ ∂volume, z ∉ frontier D := by simpa only [ae_iff,not_not,setOf_mem_eq] using hn
  filter_upwards [ae_restrict_mem hc.isClosed.measurableSet,ae_restrict_of_ae hh] with z hz he
  by_contra ht
  exact he ⟨subset_closure hz,ht⟩

include hc hs hb in
theorem patched_tendsto (hn : volume (frontier D) = 0)
    {δ : ℕ → ℝ} (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    IntegrableOn H.baseDensity D ∧
      Tendsto (fun n => (H.patched K (hp n)).total D) atTop (𝓝 H.energy) := by
  let F := fun n => (H.patched K (hp n)).baseDensity
  obtain ⟨B,hB⟩ := patched_bound hc hs hb
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict D) :=
    ((H.patched K (hp n)).integrableOn hc hs).1
  have hu (z : ℂ) (hz : z ∈ D) (n : ℕ) : ‖F n z‖ ≤ B := by
    rw [Real.norm_of_nonneg (show 0 ≤ F n z from (H.patched K (hp n)).baseDensity_nonneg z)]
    exact hB z hz _ _
  have hd : Tendsto (fun n => 4 * δ n) atTop (𝓝 0) := by simpa only [mul_zero] using ht.const_mul 4
  have hlim : ∀ᵐ z ∂volume.restrict D, Tendsto (fun n => F n z) atTop (𝓝 (H.baseDensity z)) := by
    filter_upwards [interior_ae hc hn] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd.eventually (eventually_lt_nhds (Collar.depth_pos hc hz))] with n h
    exact (H.patched_eq K (hp n) (hs (interior_subset hz)) h).symm
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hc.measure_ne_top
  have he := ae_restrict_mem (μ := volume) hc.isClosed.measurableSet
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) B ?_,
    tendsto_integral_of_dominated_convergence (fun _ => B) hm (integrable_const B)
      (fun n => he.mono fun z hz => hu z hz n) hlim⟩
  filter_upwards [hlim,he] with z hz hz'
  exact le_of_tendsto hz.norm (.of_forall (hu z hz'))

include hc hs hb in
theorem collar_le_energy (hn : volume (frontier D) = 0) :
    collarEnergy K D ≤ H.energy := by
  have hp (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := by positivity
  have ht := (patched_tendsto hc hs hb hn hp tendsto_one_div_add_atTop_nhds_zero_nat).2
  exact ge_of_tendsto ht (.of_forall fun n => collar_le (H.patched_admissible K (hp n) hc))

end
end ZilberPink.Energy.Dirichlet.Trial
