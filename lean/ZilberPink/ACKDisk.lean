import ZilberPink.ACKLift
import ZilberPink.ACBDescent

/-!
# Finite coverings over a punctured disk

One cyclic pullback simultaneously trivializes
all lifts. Near the puncture, all fibers come
from arbitrarily small nonzero parameters.
-/

namespace ZilberPink.Energy.Hermitian.EndCover

open Set Filter Coordinates.DiskMetric
open scoped Topology

theorem exists_disk_lifts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsCoveringMap π) (hfin : ∀ y, (π ⁻¹' {y}).Finite) {p : ℂ} {R : ℝ} (hr : 0 < R)
    {g : ℂ → Y} (hg : ContinuousOn g (finiteEnd p R)) :
    ∃ (I : Type) (_ : Finite I) (m : ℕ) (L : I → ℂ → X), 0 < m ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
        powerDisk p (R/2) m z ∈ finiteEnd p R ∧ (∀ i, ContinuousAt (L i) z) ∧
          π ⁻¹' {g (powerDisk p (R/2) m z)} = range (fun i => L i z) := by
  obtain ⟨k,hk,hmap⟩ := exists_positive_parameter p (half_pos hr) (half_lt_self hr)
  let P := param p (R/2) k
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun z => (analytic p _ _ z).continuousAt
  have hc : ContinuousOn (g ∘ P) upper := hg.comp hP.continuousOn hmap
  obtain ⟨I,hI,m,F,hm,hF,he,hper⟩ := exists_periodic_lifts hπ hfin hc k
    (fun z _ j => congrArg g (parameter_period p hk z j))
  let A := fun t => logParameter k m (Complex.log t)
  refine ⟨I,hI,m,fun i => F i ∘ A,hm,fun z hn hz => ?_⟩
  have hu : A z ∈ upper := logParameter_mem hk _ (by rw [Complex.exp_log hn]; exact hz.le)
  have hh : P (A z) = powerDisk p (R/2) m z := by
    unfold P A
    rw [param_logParameter p _ hk.ne',Complex.exp_log hn]
  refine ⟨hh ▸ hmap hu,fun i => ?_,?_⟩
  · obtain ⟨b,hb,hb₀,he⟩ := logParameter_local (p := p) (r := R/2) hk (hper i) hn hz
    exact (((hF i).continuousAt (isOpen_upper.mem_nhds hu)).comp_of_eq hb hb₀).congr_of_eventuallyEq
      (he.mono fun _ hv => hv.2.2)
  rw [← hh]
  exact he _ hu

theorem eventually_powerDisk_image {p : ℂ} {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m)
    {U : Set ℂ} (hU : U ∈ 𝓝[≠] (0 : ℂ)) :
    ∀ᶠ t in 𝓝[≠] p, ∃ z ∈ U, z ≠ 0 ∧ ‖z‖ < 1 ∧ powerDisk p r m z = t := by
  let V := {z : ℂ | (z ≠ 0 → z ∈ U) ∧ ‖z‖ < 1}
  have hV : V ∈ 𝓝 0 := (eventually_nhdsWithin_iff.mp hU).and
    (continuousAt_id.norm.eventually_lt continuousAt_const (by simp))
  have he : powerDisk p r m '' V ∈ 𝓝 p := by
    rw [← map_nhds_powerDisk hr hm]
    exact image_mem_map hV
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he] with t ht he
  obtain ⟨z,hz,rfl⟩ := he
  have hn : z ≠ 0 := fun h => ht (by rw [h,powerDisk_zero hm]; exact mem_singleton _)
  exact ⟨z,hz.1 hn,hn,hz.2,rfl⟩

end ZilberPink.Energy.Hermitian.EndCover
