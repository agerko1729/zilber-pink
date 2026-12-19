import ZilberPink.YHBase
import ZilberPink.YHDensity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Restricting a smooth metric to a lifted disk

The lift is extended to a slightly larger disk before
differentiating. A clipped lift on the boundary need
not be differentiable.
-/

namespace ZilberPink.Energy.Hermitian.FlatMetric

open Filter Metric MeasureTheory Set
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} (M : FlatMetric X ρ)

noncomputable def total (U : Set ℂ) : ℝ := ∫ z in U, M.baseDensity z

structure Fits {D : Disk} (L : DiskLift X.proj D) (P : Chart r) : Prop where
  disk : P.disk = D
  values : ∀ z ∈ D.region, P.H z = M.value (L.lift z)
  energy : P.energy = M.total D.region

theorem exists_chart {D : Disk} (L : DiskLift X.proj D) : ∃ P, M.Fits L P := by
  have hD : D.region ⊆ X.base := fun z hz => (L.proj z hz) ▸ (X.proj (L.lift z)).property
  obtain ⟨ε, hp, he⟩ := D.compact.exists_cthickening_subset_open X.open_base hD
  rw [Disk.region, cthickening_closedBall hp.le D.pos.le] at he
  let E : Disk := ⟨D.center, ε + D.radius, add_pos hp D.pos⟩
  have sub : D.region ⊆ ball E.center E.radius := closedBall_subset_ball (lt_add_of_pos_left _ hp)
  have hm : D.center ∈ D.region := mem_closedBall_self D.pos.le
  obtain ⟨K, hk⟩ := exists_diskLift (D := E) X.cover he (L.proj D.center hm)
  have hg := K.agree L X.cover ⟨ball_subset_closedBall (sub hm), hm⟩ hk
  have hl (z : ℂ) (hz : z ∈ D.region) : ∀ᶠ w in 𝓝 z, X.z (K.lift w) = w := by
    filter_upwards [isOpen_ball.mem_nhds (sub hz)] with w hw
    exact K.proj w (ball_subset_closedBall hw)
  let P : Chart r := ⟨D, M.value ∘ K.lift, fun z _ => M.pos _,
    fun z hz => (M.local_lift K.lift K.cont.continuousAt (hl z hz)).1⟩
  refine ⟨P, rfl, fun z hz => congrArg M.value (hg ⟨ball_subset_closedBall (sub hz), hz⟩), ?_⟩
  exact setIntegral_congr_fun isClosed_closedBall.measurableSet
    fun z hz => (M.local_lift K.lift K.cont.continuousAt (hl z hz)).2

theorem total_mono {U W : Set ℂ} (hi : IntegrableOn M.baseDensity W) (hs : U ⊆ W) :
    M.total U ≤ M.total W :=
  setIntegral_mono_set hi (.of_forall M.baseDensity_nonneg) (.of_forall hs)

end ZilberPink.Energy.Hermitian.FlatMetric
