import ZilberPink.TrialSmoothUniform
import ZilberPink.TrialSmoothCutoff

/-!
# Blending the local means with the original metric
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)
variable {D : Set ℂ} (B : Plateau D X.base)

def Ready (n : ℕ) : Prop := ∀ z ∈ tsupport B.f, SmoothAbove H n z

theorem ready : ∀ᶠ n in atTop, Ready H B n := uniform_smooth H B.compact B.inside

def field (n : ℕ) (p : Ω) := blend (B.f (X.z p)) (mean H n p) (H.value p)

theorem germ (n : ℕ) (L : Sheet X) {z : ℂ} (hz : z ∈ L.region) :
    field H B n ∘ L.lift =ᶠ[𝓝 z] blendField B.f (mean H n ∘ L.lift) (H.value ∘ L.lift) := by
  filter_upwards [L.open_region.eventually_mem hz] with y hy
  simp only [Function.comp_apply,field,blendField,L.proj y hy]

theorem smooth_field {n : ℕ} (hn : Ready H B n) (L : Sheet X) {z : ℂ} (hz : z ∈ L.region) :
    ContDiffAt ℝ 1 (field H B n ∘ L.lift) z := by
  by_cases h : z ∈ tsupport B.f
  · exact (smoothBlend ((hn z h L hz).at.of_le (by simp)) (sheet_smooth H L hz)
      (B.smooth.contDiffAt.of_le (by simp))).congr_of_eventuallyEq (germ H B n L hz)
  apply (sheet_smooth H L hz).congr_of_eventuallyEq
  filter_upwards [germ H B n L hz,notMem_tsupport_iff_eventuallyEq.mp h] with y hy he
  rw [hy]
  simp [blendField,blend,he]

end
end ZilberPink.Energy.TrialSmooth
