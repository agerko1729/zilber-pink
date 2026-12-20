import ZilberPink.PlaneBundleTransition

/-!
# Normalizing the smooth cutoffs and controlling their derivatives
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

open RiemannCover CauchySystem Metric
open scoped ContDiff
variable {r : ℕ} {A : Atlas r}

namespace Cutoffs

variable (P : Cutoffs A)

def total (z : ℂ) := ∑ i, star (P.g i z) * P.g i z

theorem total_ne (z : ℂ) : P.total z ≠ 0 := by
  have he : P.total z = (↑(∑ i, ‖P.g i z‖^2) : ℂ) := by
    simp [total,Complex.conj_mul']
  obtain ⟨i,hi⟩ := P.one z
  rw [he,Complex.ofReal_ne_zero]
  exact (Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,by simp [hi.self_of_nhds]⟩).ne'

def dual (i : P.ι) (z : ℂ) := star (P.g i z) / P.total z

theorem dual_smooth (i : P.ι) (z : ℂ) : CauchySystem.smooth (P.dual i) z := by
  have h (j) : CauchySystem.smooth (star (P.g j)) z := (P.smooth j).star z
  have ht : CauchySystem.smooth P.total z := ContDiffAt.sum fun j _ => (h j).mul (P.smooth j z)
  have hk : ContDiffAt ℝ ∞ (fun v : ℂ => v⁻¹) (P.total z) :=
    smooth_analytic (analyticAt_id.inv (P.total_ne z))
  unfold dual
  simp only [div_eq_mul_inv]
  exact (h i).mul (hk.comp z ht)

theorem partition (z : ℂ) : (∑ j, P.dual j z * P.g j z) = 1 := by
  simp only [dual,div_mul_eq_mul_div,← Finset.sum_div]
  exact div_self (P.total_ne z)

theorem deriv_compact (i : P.ι) : HasCompactSupport (D (P.g i)) := by
  refine (isCompact_closedBall (0:ℂ) P.R).of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ isClosed_closedBall)
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! ht
  have h := ((continuous_norm.tendsto z).eventually (lt_mem_nhds ht)).mono (fun t h => P.outer t h)
  by_cases he : i = P.last
  · subst i
    exact hz (W_local plus (h.mono fun _ hh => hh.1))
  exact hz (W_local plus (h.mono fun _ hh => hh.2 i he))

theorem deriv_supported (i : P.ι) : tsupport (D (P.g i)) ⊆ A.U (P.idx i) :=
  (support_W plus).trans (P.supported i)

theorem dual_zero {i : P.ι} {z : ℂ} (h : z ∉ A.U (P.idx i)) : P.dual i =ᶠ[𝓝 z] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun hh => h (P.supported i hh))] with t ht
  simp [dual,ht]

end Cutoffs

end PlaneBundle
end
end ZilberPink.Coordinates
