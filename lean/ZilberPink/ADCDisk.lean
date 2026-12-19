import ZilberPink.ACPLocus
import ZilberPink.ADCMeromorphic

/-!
# Meromorphic projective curves

At the puncture, meromorphy is tested in one standard
affine chart. The value assigned at the puncture is immaterial.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {S : Set X}
  {g : ℂ → X} {p : ℂ}

def MeromorphicCurveAt (M : ProjectiveModel X n) (g : ℂ → X) (p : ℂ) : Prop :=
  ∃ j, (∀ᶠ z in 𝓝[≠] p, M.rep (g z) j ≠ 0) ∧ ∀ i, MeromorphicAt (fun z => M.chart j (g z) i) p

def MeromorphicDiskTest (M : ProjectiveModel X n) (S : Set X) : Prop :=
  ∀ g : ℂ → X, (∀ t ∈ finiteEnd 0 1, M.HolomorphicCurveAt g t) → M.MeromorphicCurveAt g 0 →
    (∃ᶠ t in 𝓝[≠] (0 : ℂ), g t ∈ S) → ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t ∈ S

theorem DiskTest.meromorphic (h : M.DiskTest S) : M.MeromorphicDiskTest S :=
  fun g hg _ => h g hg

theorem HolomorphicCurveAt.analytic_chart (h : M.HolomorphicCurveAt g p) {j : Fin n}
    (hj : M.rep (g p) j ≠ 0) : AnalyticAt ℂ (M.chart j ∘ g) p := by
  obtain ⟨l,hl,ha⟩ := h
  refine analyticAt_pi_iff.mpr fun i => ?_
  apply ((analyticAt_pi_iff.mp ha i).div (analyticAt_pi_iff.mp ha j)
    (div_ne_zero hj hl.self_of_nhds)).congr
  filter_upwards [hl] with t ht
  exact div_div_div_cancel_right₀ ht _ _

theorem MeromorphicCurveAt.chart (h : M.MeromorphicCurveAt g p) (j i : Fin n) :
    MeromorphicAt (fun z => M.chart j (g z) i) p := by
  obtain ⟨l,hl,ha⟩ := h
  apply ((ha i).div (ha j)).congr
  filter_upwards [hl] with z hz
  exact div_div_div_cancel_right₀ hz _ _

theorem eventually_mem_unitDisk : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ finiteEnd 0 1 := by
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 := continuousAt_id.norm.eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with z hn hz
  exact ⟨by simpa using hn,by simpa using hz⟩

end ZilberPink.Coordinates.ProjectiveModel
