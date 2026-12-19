import ZilberPink.RayDegreeChart

/-!
# A common tube and constant for finitely many analytic coefficients
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

variable {k d : ℕ} {A : Type*} {S : Finset A} {c : A → Args k d → ℂ} {R ε M : ℝ}

def regular (S : Finset A) (c : A → Args k d → ℂ) (R : ℝ) : Prop :=
  ∀ a ∈ S, ∀ x, ‖x‖ ≤ R → AnalyticAt ℝ (c a) (0,x)

theorem bounded.mono (h : bounded S c R ε M) {s L : ℝ} (hs : s ≤ ε) (hL : M ≤ L) :
    bounded S c R s L := by
  have ht : box k d R s ⊆ box k d R ε :=
    fun _ hx => ⟨Metric.closedBall_subset_closedBall hs hx.1,hx.2⟩
  intro a ha x hx
  obtain ⟨h₁,h₂⟩ := h a ha x (ht hx)
  exact ⟨h₁.trans hL,fun y hy => (h₂ y (ht hy)).trans (mul_le_mul_of_nonneg_right hL dist_nonneg)⟩

theorem regular.bounded (h : regular S c R) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ bounded S c R ε M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,1,one_pos,one_pos,by simp [RayDegree.bounded]⟩
  | insert b S _ ih =>
    obtain ⟨ε,M,he,hM,hm⟩ := ih fun a ha => h a (Finset.mem_insert_of_mem ha)
    obtain ⟨s,L,hs,hl⟩ := analytic_bound (h b (Finset.mem_insert_self ..))
    have hb : RayDegree.bounded {b} c R s L := by simpa only [RayDegree.bounded,Finset.mem_singleton,
      forall_eq] using hl
    refine ⟨min s ε,max L M,lt_min hs he,hM.trans_le (le_max_right _ _),fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with ha | ha
    · exact hb.mono (min_le_left _ _) (le_max_left _ _) a (Finset.mem_singleton.mpr ha)
    exact hm.mono (min_le_right _ _) (le_max_right _ _) a ha
end
end ZilberPink.Coordinates.JointCusp.RayDegree
