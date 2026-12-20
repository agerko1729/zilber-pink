import ZilberPink.FaceGrowthNorm
import ZilberPink.WeilDiskPair
import ZilberPink.PointMotionTrace

/-! The reference Weil operator controls a varying metric as soon as
it belongs to the linear span of operators with bounded distortion. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {α : Type} {l : Filter α} {H : α → Mat r} {B : Mat r}

def Bound (l : Filter α) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : α → Mat r) (A : Mat r) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ v, star v = v → sq w a Q (H i) (A.mulVec v) ≤ C * sq w a Q (H i) v

theorem bound_span (hH : ∀ᶠ i in l, Polarized w a Q (H i)) {S : Set (Mat r)} {A : Mat r}
    (h : ∀ T ∈ S, Bound l w a Q H T) (hA : A ∈ Submodule.span ℂ S) : Bound l w a Q H A := by
  induction hA using Submodule.span_induction with
  | mem A hA => exact h A hA
  | zero => exact ⟨0, le_rfl, .of_forall fun _ _ _ => by simp [DiskMetric.sq,MetricCompact.quadratic]⟩
  | add A B _ _ ha hb =>
    obtain ⟨C,hC,ha⟩ := ha
    obtain ⟨D,hD,hb⟩ := hb
    refine ⟨2*(C+D), by positivity, ?_⟩
    filter_upwards [ha,hb,hH] with i ha hb hi v hv
    rw [Matrix.add_mulVec]
    linarith only [WeightEstimate.sq_sum hi (A.mulVec v) (B.mulVec v),ha v hv,hb v hv]
  | smul c A _ ha =>
    obtain ⟨C,hC,ha⟩ := ha
    refine ⟨‖c‖^2 * C,by positivity,ha.mono fun i hi v hv => ?_⟩
    rw [Matrix.smul_mulVec,WeightEstimate.sq_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi v hv) (by positivity)

def Majorizes (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H B : Mat r) (C : ℝ) : Prop :=
  ∀ v, star v = v → sq w a Q H v ≤ C * sq w a Q B v

theorem Majorizes.trans {F G : Mat r} {C D : ℝ} (h : Majorizes w a Q F G C) (h' : Majorizes w a Q G B D)
    (hc : 0 ≤ C) : Majorizes w a Q F B (C*D) := by
  intro v hv
  rw [mul_assoc]
  exact (h v hv).trans (mul_le_mul_of_nonneg_left (h' v hv) hc)

theorem compare_center (hB : Polarized w a Q B) (hH : ∀ᶠ i in l, Polarized w a Q (H i))
    (h : Bound l w a Q H (torusOperator w a B Complex.I)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, Majorizes w a Q (H i) B C := by
  obtain ⟨D,hD,h⟩ := h
  refine ⟨(1+D)/2,by positivity,?_⟩
  filter_upwards [hH,h] with i hi hk
  apply comparison_symm hi hB
  intro v hv
  have he : sq w a Q (H i) (dual w a B v) ≤ D * sq w a Q (H i) v := hk v hv
  linarith only [paired_lower hB hi v hv,he]

def Bounded (l : Filter α) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : α → Mat r) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ j, (weilForm w a Q (H i) j j).re ≤ C

theorem bounded_of_comparison {D : ℝ} (h : ∀ᶠ i in l, Majorizes w a Q (H i) B D) : Bounded l w a Q H := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j : Fin r => D * (weilForm w a Q B j j).re)).bddAbove
  refine ⟨max C 0,le_max_right ..,h.mono fun i hi j => ?_⟩
  have ht := hi (Pi.single j 1) (by simp)
  simp [DiskMetric.sq,MetricCompact.quadratic] at ht
  exact ht.trans ((hC (mem_range_self j)).trans (le_max_left ..))

end
end ZilberPink.Coordinates.ClosedFamily
