import ZilberPink.TowerGrowthLines

/-!
# Uniform Lipschitz control near a compact box of real parts
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

abbrev Args (k d : ℕ) := (Vec k × Vec d) × (Fin k → ℝ)

variable {k d : ℕ} {A : Type*} {R : ℝ}

def box (k d : ℕ) (R ε : ℝ) : Set (Args k d) :=
  Metric.closedBall 0 ε ×ˢ Metric.closedBall 0 R

def bounded (S : Finset A) (c : A → Args k d → ℂ) (R ε M : ℝ) : Prop :=
  ∀ a ∈ S, ∀ x ∈ box k d R ε, ‖c a x‖ ≤ M ∧
    ∀ y ∈ box k d R ε, ‖c a x - c a y‖ ≤ M * dist x y

theorem analytic_bound {f : Args k d → ℂ}
    (h : ∀ x : Fin k → ℝ, ‖x‖ ≤ R → AnalyticAt ℝ f (0,x)) :
    ∃ ε M : ℝ, 0 < ε ∧ ∀ x ∈ box k d R ε, ‖f x‖ ≤ M ∧
      ∀ y ∈ box k d R ε, ‖f x - f y‖ ≤ M * dist x y := by
  have ha : {(0 : Vec k × Vec d)} ×ˢ Metric.closedBall 0 R ⊆ {z | AnalyticAt ℝ f z} := by
    rintro ⟨z,x⟩ ⟨rfl,hx⟩
    exact h x (by simpa using hx)
  obtain ⟨V,W,hV,_,hz,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall 0 R) (isOpen_analyticAt ℝ f) ha
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hz (mem_singleton _)))
  let K := box k d R (ε/2)
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hf (z : Args k d) (ht : z ∈ K) : AnalyticAt ℝ f z :=
    hVW ⟨hε (lt_of_le_of_lt ht.1 (half_lt_self he)),hW ht.2⟩
  have hl : LocallyLipschitzOn K f := by
    intro z ht
    obtain ⟨L,U,hU,hL⟩ := (hf z ht).hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨L,U,nhdsWithin_le_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hL.continuousOn
  refine ⟨ε/2,max C (L:ℝ),half_pos he,fun x hx => ⟨(hC _ hx).trans (le_max_left _ _),fun y hy => ?_⟩⟩
  rw [← dist_eq_norm]
  exact (hL.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
end
end ZilberPink.Coordinates.JointCusp.RayDegree
