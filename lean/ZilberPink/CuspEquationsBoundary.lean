import ZilberPink.CuspEquationsChart
import ZilberPink.CuspEquationsData
import ZilberPink.FaceGrowthProportional

/-! # Boundary conditions on a weight-zero logarithmic chart -/

namespace ZilberPink.Coordinates.Variation

open Matrix Set ProjectiveModel JointCusp

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem PowerCusp.common_of_proportional {k d : ℕ} {f : Vec k × Vec d → X} {V : Variation M r}
    (P : V.PowerCusp f) {c : Fin k → ℝ} {N : Mat r} (hc : ∀ i, 0 < c i) (h : ∀ i, P.N i = (c i:ℂ) • N) :
    P.Common := by
  obtain ⟨D⟩ := WeightEstimate.exists_chains (P.logs.rational_ray 1) (nilpotent_generator P.logs.commute P.logs.nilp _)
  exact ⟨D,P.logs.commonWeights_of_proportional D hc h⟩

variable {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)

theorem powerCusp_chart {x} (A : M.CuspChart U x) : Nonempty (V.PowerCusp (openValue U ∘ A.g)) := by
  apply V.exists_powerCusp A.positive
  intro y hy ht d f hf he
  have hh : ‖y‖ < 1 := max_lt ((pi_norm_lt_iff zero_lt_one).mpr fun j => (hy j).2) (mem_ball_zero_iff.mp ht)
  obtain ⟨hg,hu⟩ := A.source y hh
  have hx := hu.mpr (divisor_ne.mpr (fun i => (hy i).1))
  exact (hg f hf he).openValue (by simpa only [Function.comp_apply,he] using hx)

def BoundedBoundary : Prop :=
  ∀ x ∉ U, ∃ (A : M.CuspChart U x) (P : V.PowerCusp (openValue U ∘ A.g)), P.Bounded

def CommonBoundary : Prop :=
  ∀ x ∉ U, ∃ (A : M.CuspChart U x) (P : V.PowerCusp (openValue U ∘ A.g)), P.Common

theorem commonBoundary_of_exactCrossing (hb : M.ExactCrossing U)
    (hc : ∀ x ∉ U, ∀ (A : M.CuspChart U x) (P : V.PowerCusp (openValue U ∘ A.g)), P.Common) : V.CommonBoundary := by
  intro x hx
  obtain ⟨A⟩ := hb.chart hx
  obtain ⟨P⟩ := V.powerCusp_chart A
  exact ⟨A,P,hc x hx A P⟩

theorem CommonBoundary.bounded {V : Variation (M.restrictOpen ho) r} (hb : V.CommonBoundary) (hw : V.weight = 0) :
    V.BoundedBoundary := by
  intro x hx
  obtain ⟨A,P,hP⟩ := hb x hx
  exact ⟨A,P,P.bounded_of_common hw A.positive hP⟩

end ZilberPink.Coordinates.Variation
