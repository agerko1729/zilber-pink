import ZilberPink.SchneiderCurve
import ZilberPink.RatioLogPerturb

/-! Uniform Lipschitz control under a small perturbation of a period. -/

namespace ZilberPink.Schneider.Curve

open Filter RatioLog CauchyJet
open scoped Topology
noncomputable section

variable (D : Curve) {u : ℂ}

theorem line_disk_gap (hu : u ∉ D.L.lattice) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ B ∧ DiskBound (D.line u 1) ρ B ∧
      ∀ β : ℂ, ‖β-D.tau‖ ≤ 1 → DiskBound (D.line u β) ρ B ∧
        ∀ z : ℂ, ‖z‖ ≤ ρ → ‖D.line u β z - D.line u D.tau z‖ ≤ B*‖β-D.tau‖ := by
  obtain ⟨K,U,hU,hK⟩ := (D.x_analytic hu).hasStrictFDerivAt.exists_lipschitzOnWith
  let B := 1 + ‖D.xFn u‖ + K
  have hb : 1 ≤ B := by unfold B;linarith [norm_nonneg (D.xFn u),K.coe_nonneg]
  have hb' : (K:ℝ) ≤ B := by unfold B; linarith [norm_nonneg (D.xFn u)]
  have hm : ∀ᶠ z in 𝓝 u, z ∉ D.L.lattice ∧ ‖D.xFn z‖ ≤ B ∧ z ∈ U := by
    have hv : ‖D.xFn u‖ < B := by unfold B; linarith [K.coe_nonneg]
    filter_upwards [D.L.isClosed_lattice.isOpen_compl.eventually_mem hu,
      (D.x_analytic hu).continuousAt.norm.eventually_lt continuousAt_const hv,hU] with t ht ht' ht''
    exact ⟨ht,ht'.le,ht''⟩
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hm
  let R := 1 + ‖D.tau‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  let ρ := min 1 (r/(2*R))
  have hp : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hp' : ρ ≤ 1 := min_le_left _ _
  have hloc (α : ℂ) (ha : ‖α‖ ≤ R) (z) (hz : ‖z‖ ≤ ρ) : u+α*z ∈ Metric.ball u r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul]
    refine (mul_le_mul ha (hz.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)).trans_lt ?_
    rw [show R*(r/(2*R)) = r/2 by field_simp]
    exact half_lt_self hr
  have hd (α : ℂ) (ha : ‖α‖ ≤ R) : DiskBound (D.line u α) ρ B :=
    ⟨hp,fun z hz => D.line_analytic (hh (hloc α ha z hz)).1,fun z hz => (hh (hloc α ha z hz)).2.1⟩
  refine ⟨ρ,B,hp,hp',hb,hd 1 (by simpa),fun β hβ => ?_⟩
  have hβ' : ‖β‖ ≤ R := by
    rw [← sub_add_cancel β D.tau]
    exact (norm_add_le _ _).trans (add_le_add_left hβ _)
  refine ⟨hd β hβ',fun z hz => ?_⟩
  have hτ : ‖D.tau‖ ≤ R := le_add_of_nonneg_left zero_le_one
  have he := hK.dist_le_mul _ (hh (hloc β hβ' z hz)).2.2 _ (hh (hloc _ hτ z hz)).2.2
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← sub_mul,norm_mul] at he
  exact he.trans (mul_le_mul hb' (mul_le_of_le_one_right (norm_nonneg _) (hz.trans hp'))
    (by positivity) (by positivity))

end
end ZilberPink.Schneider.Curve
