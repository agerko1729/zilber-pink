import ZilberPink.LegendreDeltaNome
import ZilberPink.LegendreTransition

/-!
# Gluing the discriminant quotient on the Legendre parameter plane
-/

namespace ZilberPink.Legendre.Delta

open Function Set Filter
open scoped Topology
noncomputable section

variable {z : ℂ}

theorem tau_T_or (hz : z.im ≠ 0) : tau (T z) = tau z + 1 ∨ tau (T z) = tau z - 1 := by
  rw [Patch.tau_T hz]
  unfold Patch.shift Legendre.unit
  split_ifs <;> simp [sub_eq_add_neg]

theorem h_tau_T (hz : z.im ≠ 0) : h (tau (T z)) = h (tau z) := by
  have hp : 0 < (tau z).im := Patch.middle.positive_value (cut_nonreal hz)
  rcases tau_T_or hz with he | he
  · rw [he,h_add_one hp]
  rw [he,h_sub_one hp]

theorem g_tau_T_add_one (hz : z.im ≠ 0) : g (tau (T z)+1) = g (tau z) := by
  have hp : 0 < (tau z).im := Patch.middle.positive_value (cut_nonreal hz)
  rcases tau_T_or hz with he | he
  · rw [he,show tau z+1+1 = tau z+2 by ring,g_add_two hp]
  rw [he,sub_add_cancel]

theorem nome_tau_T (hz : z.im ≠ 0) : nome (tau (T z)) = -nome (tau z) := by
  rcases tau_T_or hz with he | he
  · rw [he,nome_add_one]
  rw [he,nome_sub_one]

def branch : Patch → ℂ → ℂ
  | .middle => h
  | .left => h
  | .right => fun u => g (u+1)

def quotient (z : ℂ) : ℂ := branch (Patch.pick z) ((Patch.pick z).value z)

theorem nonreal_branch (i : Patch) (hz : z.im ≠ 0) : branch i (i.value z) = h (tau z) := by
  cases i
  · rfl
  · exact h_tau_T hz
  change g (tau (T (S z))+1) = h (tau z)
  rw [g_tau_T_add_one (by simpa [S_im] using hz),tau_S (cut_nonreal hz),
    g_neg_inv (tau_upper (cut_nonreal hz).1 (cut_nonreal hz).2)]

theorem quotient_nonreal (hz : z.im ≠ 0) : quotient z = h (tau z) :=
  nonreal_branch (Patch.pick z) hz

theorem analytic_quotient (h₀ : z ≠ 0) (h₁ : z ≠ 1) : AnalyticAt ℂ quotient z := by
  let i := Patch.pick z
  have hi : z ∈ i.region := Patch.covers h₀ h₁
  have ha (j : Patch) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ (branch j) w := by
    cases j
    · exact analytic_h hw
    · exact analytic_h hw
    have ht : AnalyticAt ℂ (fun u : ℂ => u+1) w := analyticAt_id.add analyticAt_const
    exact (analytic_g (add_one_pos hw)).comp_of_eq ht rfl
  apply ((ha i (i.positive_value hi)).comp (i.analytic_value hi)).congr
  filter_upwards [i.isOpen.mem_nhds hi,eventually_ne_nhds h₀,eventually_ne_nhds h₁] with w hw hw₀ hw₁
  change branch i (i.value w) = quotient w
  by_cases he : i = Patch.pick w
  · rw [he,quotient]
  have hj := Patch.overlap hw (Patch.covers hw₀ hw₁) he
  rw [nonreal_branch i hj,quotient_nonreal hj]

theorem frequently_nonreal (x : ℂ) : ∃ᶠ z in 𝓝 x, z.im ≠ 0 := by
  by_cases he : x.im = 0
  swap
  · exact (Complex.continuous_im.continuousAt.eventually_ne he).frequently
  rw [frequently_iff]
  intro W hW
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨x + (↑(r/2) : ℂ)*Complex.I,h ?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (_root_.half_pos hr)]
    exact half_lt_self hr
  simp [Complex.mul_im,he,hr.ne']

theorem eq_of_nonreal {f g : ℂ → ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (he : ∀ᶠ x in 𝓝 z, x.im ≠ 0 → f x = g x) : f z = g z := by
  by_contra hn
  obtain ⟨t,ht,he,hu⟩ := ((frequently_nonreal z).and_eventually
    (he.and ((hf.sub hg).eventually_ne (sub_ne_zero.mpr hn)))).exists
  exact hu (sub_eq_zero.mpr (he ht))

theorem T_ne_one (hz : z ≠ 1) : T z ≠ 1 := by
  intro he
  have ht := (div_eq_iff (sub_ne_zero.mpr hz)).mp he
  exact one_ne_zero (by linear_combination ht : (1:ℂ) = 0)

theorem quotient_T (h₀ : z ≠ 0) (h₁ : z ≠ 1) : quotient (T z) = quotient z := by
  have ht := analytic_quotient (z := T z) (div_ne_zero h₀ (sub_ne_zero.mpr h₁)) (T_ne_one h₁)
  apply eq_of_nonreal (ht.comp (analytic_T h₁)).continuousAt (analytic_quotient h₀ h₁).continuousAt
  exact .of_forall fun t h => by rw [comp_apply,quotient_nonreal h,quotient_nonreal (T_im_ne h),h_tau_T h]

end
end ZilberPink.Legendre.Delta
