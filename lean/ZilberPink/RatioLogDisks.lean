import ZilberPink.CauchyJetTail
import Mathlib.Analysis.Complex.AbsMax

/-!
# A maximum principle on a disk punctured at finitely many nodes
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] {R ρ B : ℝ} {f : ℂ → ℂ} {v : I → ℂ}

theorem annular {z : ℂ}
    (hf : ∀ z, ‖z‖ ≤ R → (∀ i, ρ ≤ ‖z-v i‖) → AnalyticAt ℂ f z)
    (houter : ∀ z, ‖z‖ = R → (∀ i, ρ ≤ ‖z-v i‖) → ‖f z‖ ≤ B)
    (hinner : ∀ z, ‖z‖ ≤ R → (∀ i, ρ ≤ ‖z-v i‖) → (∃ i, ‖z-v i‖ = ρ) → ‖f z‖ ≤ B)
    (hz : ‖z‖ < R) (hi : ∀ i, ρ < ‖z-v i‖) : ‖f z‖ ≤ B := by
  let U := {w : ℂ | ‖w‖ < R} ∩ ⋂ i, {w | ρ < ‖w-v i‖}
  let D := {w : ℂ | ‖w‖ ≤ R} ∩ ⋂ i, {w | ρ ≤ ‖w-v i‖}
  have ho : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  have hc : IsClosed D := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hu : closure U ⊆ D := closure_minimal (fun w hw => ⟨(show ‖w‖ < R from hw.1).le,mem_iInter.mpr
    fun i => (show ρ < ‖w-v i‖ from mem_iInter.mp hw.2 i).le⟩) hc
  have hb : Bornology.IsBounded U := Metric.isBounded_ball.subset
    (show U ⊆ Metric.ball 0 R from fun _ hw => mem_ball_zero_iff.mpr hw.1)
  have ha : DifferentiableOn ℂ f (closure U) := fun w hw =>
    (hf w (hu hw).1 (mem_iInter.mp (hu hw).2)).differentiableAt.differentiableWithinAt
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hb ha.diffContOnCl _ (subset_closure (show z ∈ U from ⟨hz,mem_iInter.mpr hi⟩))
  intro w hw
  obtain ⟨hw',hn⟩ := hw
  rw [ho.interior_eq] at hn
  have hw₁ : ‖w‖ ≤ R := (hu hw').1
  have hw₂ : ∀ i, ρ ≤ ‖w-v i‖ := mem_iInter.mp (hu hw').2
  rcases hw₁.eq_or_lt with h | h
  · exact houter w h hw₂
  refine hinner w hw₁ hw₂ ?_
  by_contra! hh
  exact hn ⟨h,mem_iInter.mpr fun i => lt_of_le_of_ne (hw₂ i) (hh i).symm⟩

def shift (f : ℂ → ℂ) (x : ℂ) := fun z : ℂ => f (x+z)

theorem near_node {ρ M : ℝ} {t : ℕ} {f : ℂ → ℂ} (h : DiskBound f 1 M) (hM : 1 ≤ M)
    (hr : 0 < ρ) (hρ : ρ ≤ 1/2)
    (ha : ∀ i < t, ‖coefficient f i‖ ≤ ρ^t) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖f z‖ ≤ (t+2)*M*ρ^t := by
  have hs : HasSum (fun i : ℕ => z^(i+t) • coefficient f (i+t)) (f z-partialSum f t z) :=
    (hasSum_nat_add_iff' t).mpr (h.hasSum (by linarith))
  have hg : HasSum (fun i : ℕ => (M*ρ^t)*(1/2:ℝ)^i) (2*M*ρ^t) := by
    simpa only [mul_left_comm,mul_comm,mul_assoc] using hasSum_geometric_two.mul_left (M*ρ^t)
  have he : ‖f z - partialSum f t z‖ ≤ 2*M*ρ^t := by
    refine hs.norm_le_of_bounded hg fun i => (h.term_le z _).trans ?_
    rw [div_one,Nat.add_comm i t,pow_add,← mul_assoc]
    gcongr
    exact hz.trans hρ
  have hp : ‖partialSum f t z‖ ≤ t*ρ^t := by
    calc
      _ ≤ ∑ i ∈ Finset.range t, ‖z^i • coefficient f i‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range t, ρ^t := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_smul,norm_pow]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by linarith))).trans
          (ha i (Finset.mem_range.mp hi))
      _ = _ := by simp
  have ht := mul_le_mul_of_nonneg_right hM (show 0 ≤ (t:ℝ)*ρ^t by positivity)
  linarith only [norm_sub_norm_le (f z) (partialSum f t z),he,hp,ht]

end
end ZilberPink.RatioLog
