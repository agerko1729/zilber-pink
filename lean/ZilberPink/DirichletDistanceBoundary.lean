import ZilberPink.DirichletDistanceContact
import ZilberPink.DirichletDistanceCoincidence

/-!
# Controlling the boundary speed by a scalar barrier
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Matrix Set Hermitian Filter
open scoped ComplexOrder Matrix.Norms.Frobenius Topology
noncomputable section

variable {r : ℕ} {H K : ℂ → Mat r} {z : ℂ} {B : ℂ → ℝ} {S : Set ℂ}

theorem speed_contact (hr : 0 < r) (h : MetricGerm H z) (k : MetricGerm K z) (he : H z = K z)
    (hB : Smooth B z) (hz : B z = 0) (hd : ∀ᶠ y in 𝓝 z, y ∈ S → delta (H y) (K y) ≤ B y)
    {v : ℂ} (hv : approaches S z v) : cartanSq (K z) (D v H z - D v K z) ≤ r * (D v B z)^2 := by
  let g := fun x => 2*(r:ℝ) * Real.cosh (B x)
  have hg : Smooth g z := hB.mono fun _ hu => contDiffAt_const.mul (Real.contDiff_cosh.contDiffAt.comp _ hu)
  have hq : Q H K z = g z := by
    change q (H z) (K z) = _
    rw [(q_eq h.positive.self_of_nhds k.positive.self_of_nhds).mpr he]
    simp [g,hz]
  have he' : g =ᶠ[𝓝 z] fun x => (2*(r:ℝ)) * Real.cosh (B x) := .rfl
  have h₁ : D v (Q H K) z = D v g z := by
    rw [d_Q h k,d_change hB he',hz,Real.sinh_zero,mul_zero,zero_mul,diff,he,sub_self]
  have h₂ : ∀ᶠ y in 𝓝 z, y ∈ S → Q H K y ≤ g y := by
    filter_upwards [hd,h.positive,k.positive] with y hy hH hK hs
    exact q_le_of_delta_le hr hH hK (hy hs)
  have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    simpa only [zero_smul,add_zero] using hc.tendsto 0
  have hl := contact_le (smooth_Q h k) hg hq h₁
    ((hv.and_eventually (ht.eventually h₂)).mono fun _ hy => ⟨hy.1.1,hy.2 hy.1.2⟩)
  rw [dd_Q_eq h k he,dd_change hB he',hz,Real.sinh_zero,mul_zero,zero_mul,zero_add,
    show g z = 2*(r:ℝ) from by simp [g,hz]] at hl
  linarith only [hl]

theorem density_contact (hr : 0 < r) (h : MetricGerm H z) (k : MetricGerm K z) (he : H z = K z)
    (hB : Smooth B z) (hz : B z = 0) (hd : ∀ᶠ y in 𝓝 z, y ∈ S → delta (H y) (K y) ≤ B y)
    (hu : Dense {v | approaches S z v}) :
    Hermitian.density H z ≤ 2 * Hermitian.density K z +
      2*r * ((D 1 B z)^2 + (D Complex.I B z)^2) := by
  let f := fun v => cartanSq (K z) (D v H z - D v K z)
  let g := fun v => (r:ℝ) * (D v B z)^2
  have hf : Continuous f := by unfold f D cartanSq; fun_prop
  have hg : Continuous g := by unfold g D; fun_prop
  have hsub : {v | approaches S z v} ⊆ {v | f v ≤ g v} :=
    fun _ hv => speed_contact hr h k he hB hz hd hv
  have ht (v : ℂ) : f v ≤ g v := closure_minimal hsub (isClosed_le hf hg) (hu v)
  have h₁ (v : ℂ) : cartanSq (H z) (D v H z) ≤ 2 * (cartanSq (K z) (D v K z) + g v) := by
    rw [he]
    have hl := cartanSq_add k.positive.self_of_nhds (D v K z) (D v H z - D v K z)
    rw [add_sub_cancel] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (add_le_add_right (ht v) _) (by norm_num))
  have h₂ := add_le_add (h₁ 1) (h₁ Complex.I)
  refine h₂.trans_eq ?_
  change 2 * (cartanSq (K z) (D 1 K z) + g 1) + 2 * (cartanSq (K z) (D Complex.I K z) + g Complex.I) =
    2 * (cartanSq (K z) (D 1 K z) + cartanSq (K z) (D Complex.I K z)) +
      2*r * ((D 1 B z)^2 + (D Complex.I B z)^2)
  unfold g
  ring

end
end ZilberPink.Energy.Dirichlet.TraceDistance
