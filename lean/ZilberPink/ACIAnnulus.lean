import ZilberPink.ACIBoundary

/-!
# Propagating a strict negative bound

On an annulus compare a function with multiples
of log radius. The proof uses exponentials and
the holomorphic reciprocal of the coordinate.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Filter
open scoped Topology

private theorem annulus {s R A m : ℝ} (hs : 0 < s) (hr : s < R) (ha : 0 < A)
    {u : ℂ → ℝ} (hc : ∀ z, ‖z‖ ≤ R → ContinuousAt u z ∧ MaximumGerm u z)
    (h₁ : ∀ z, ‖z‖ ≤ s → Real.exp (A * u z) / s ≤ m)
    (h₂ : ∀ z, ‖z‖ = R → Real.exp (A * u z) / R ≤ m)
    {z : ℂ} (hz : ‖z‖ ≤ R) : Real.exp (A * u z) / max ‖z‖ s ≤ m := by
  let F := fun z => Real.exp (A * u z) / max ‖z‖ s
  apply bound_of_max (u := F) (hs.trans hr) _ _ _ hz
  · intro x hx
    exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (hc x hx).1)).div
      (continuousAt_id.norm.max continuousAt_const) (hs.trans_le (le_max_right _ _)).ne'
  · intro x hx hm hh
    have hlt : s < ‖x‖ := by
      by_contra! he
      exact hm.not_ge (by simpa [F,max_eq_right he] using h₁ _ he)
    have hn := norm_pos_iff.mp (hs.trans hlt)
    have he : F =ᶠ[𝓝 x] fun t => Real.exp (A * u t) * ‖t⁻¹‖ := by
      filter_upwards [continuousAt_const.eventually_lt continuousAt_id.norm hlt] with t ht
      change s < ‖t‖ at ht
      simp only [F,max_eq_left ht.le,norm_inv,div_eq_mul_inv]
    have hmax : IsLocalMax (fun t => Real.exp (A * u t) * ‖t⁻¹‖) x := by
      filter_upwards [he,hh] with t ht hh
      exact ht.symm.le.trans (hh.trans_eq he.self_of_nhds)
    have hv := (hc x hx.le).2.weighted (analyticAt_id.inv hn) (inv_ne_zero hn) ha hmax
    filter_upwards [he,hv] with t ht hv
    exact ht.trans (hv.trans he.self_of_nhds.symm)
  intro x hx
  simpa [F,hx,max_eq_left hr.le] using h₂ x hx

theorem exists_doubling_ratio {k a b : ℝ} (hk : 0 < k) (hk' : k < 1) (hab : b < a) :
    ∃ L : ℝ, 2 < L ∧ ∀ r : ℝ, 0 < r → ∀ u : ℂ → ℝ,
      (∀ z, ‖z‖ ≤ L*r → ContinuousAt u z ∧ MaximumGerm u z ∧ u z ≤ 0) →
      (∀ z, ‖z‖ ≤ k*r → u z ≤ -a) → ∀ z, ‖z‖ ≤ 2*r → u z ≤ -b := by
  let A := Real.log (2/k) / (a-b)
  have hpos : 1 < 2/k := (one_lt_div hk).mpr (by linarith only [hk'])
  have hA : 0 < A := div_pos (Real.log_pos hpos) (sub_pos.mpr hab)
  have he : Real.exp (A * (-a)) * (2/k) = Real.exp (A * (-b)) := by
    have ht : A * (a-b) = Real.log (2/k) := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    rw [← Real.exp_log (zero_lt_one.trans hpos),← ht,← Real.exp_add]
    congr 1
    ring
  let L := 2 + Real.exp (A*a)
  have hL : 2 < L := lt_add_of_pos_right _ (Real.exp_pos _)
  refine ⟨L,hL,fun r hr u hc hi z hz => ?_⟩
  have hkL : k*r < L*r := mul_lt_mul_of_pos_right (by linarith only [hk',hL]) hr
  have hLr : 0 < L*r := (mul_pos hk hr).trans hkL
  have hq := mul_le_mul_of_nonneg_right hL.le hr.le
  let m := Real.exp (A * (-a)) / (k*r)
  have hm : 0 ≤ m := by unfold m; positivity
  have hh : Real.exp (A * u z) / max ‖z‖ (k*r) ≤ m := by
    apply annulus (mul_pos hk hr) hkL hA (fun x hx => ⟨(hc x hx).1,(hc x hx).2.1⟩) _ _ (hz.trans hq)
    · intro x hx
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi x hx) hA.le)) (mul_pos hk hr).le
    intro x hx
    have hlow : Real.exp (A*a) ≤ L := by unfold L; linarith
    have hl : Real.exp (A * u x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hA.le (hc x hx.le).2.2)
    have h : 1 ≤ Real.exp (A * (-a)) * L := by
      rw [mul_neg,Real.exp_neg,← div_eq_inv_mul]
      exact (one_le_div (Real.exp_pos _)).mpr hlow
    apply (div_le_div_iff₀ hLr (mul_pos hk hr)).mpr
    calc
      _ ≤ 1 * (k*r) := mul_le_mul_of_nonneg_right hl (mul_pos hk hr).le
      _ ≤ r := by simpa only [one_mul] using (mul_lt_of_lt_one_left hr hk').le
      _ ≤ _ := by simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right h hr.le
  have hmax : max ‖z‖ (k*r) ≤ 2*r := max_le hz (mul_le_mul_of_nonneg_right (by linarith only [hk']) hr.le)
  have hm' : m * (2*r) = Real.exp (A * (-b)) := by
    rw [← he]
    unfold m
    field_simp
  apply le_of_mul_le_mul_left _ hA
  apply Real.exp_le_exp.mp
  exact ((div_le_iff₀ ((mul_pos hk hr).trans_le (le_max_right _ _))).mp hh).trans
    ((mul_le_mul_of_nonneg_left hmax hm).trans_eq hm')

end ZilberPink.Coordinates.PuncturedLine
