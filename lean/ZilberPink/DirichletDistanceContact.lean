import ZilberPink.DirichletBochnerMaximum

/-!
# A second derivative comparison at a contact point
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Filter Set
open scoped Topology
noncomputable section

variable {f g : ℂ → ℝ} {z v : ℂ}

def approaches (S : Set ℂ) (z v : ℂ) : Prop := ∃ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 ∧ z + t • v ∈ S

theorem contact_le (hf : Smooth f z) (hg : Smooth g z) (he : f z = g z) (hd : D v f z = D v g z)
    (hh : ∃ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 ∧ f (z + t • v) ≤ g (z + t • v)) :
    D v (D v f) z ≤ D v (D v g) z := by
  by_contra! hb
  let b := (D v (D v f) z - D v (D v g) z) / 4
  have hpos : 0 < b := div_pos (sub_pos.mpr hb) (by norm_num)
  let L (t : ℝ) := z + t • v
  have hL (t : ℝ) : HasDerivAt L v t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
  have hz : L 0 = z := by simp [L]
  have hl : Tendsto L (𝓝 0) (𝓝 z) := hz ▸ (hL 0).continuousAt.tendsto
  let F (t : ℝ) := f (L t) - g (L t) - b * t^2
  let G (t : ℝ) := D v f (L t) - D v g (L t) - (2*b)*t
  have ha : ∀ᶠ t in 𝓝 0, HasDerivAt F (G t) t := by
    filter_upwards [hl.eventually hf.near,hl.eventually hg.near] with t ht hu
    have hy := ((ht.diff.hasFDerivAt.comp_hasDerivAt t (hL t)).sub
      (hu.diff.hasFDerivAt.comp_hasDerivAt t (hL t))).sub (((hasDerivAt_id' t).pow 2).const_mul b)
    convert hy using 1
    unfold G D
    ring
  have h₁ : deriv F =ᶠ[𝓝 0] G := ha.mono fun _ ht => ht.deriv
  have h₂ : deriv F 0 = 0 := by rw [h₁.eq_of_nhds]; simp [G,hz,hd]
  have h₃ : 0 < deriv (deriv F) 0 := by
    have ht : DifferentiableAt ℝ (D v f) (L 0) := hz.symm ▸ (hf.D v).diff
    have hu : DifferentiableAt ℝ (D v g) (L 0) := hz.symm ▸ (hg.D v).diff
    have hy := ((ht.hasFDerivAt.comp_hasDerivAt 0 (hL 0)).sub
      (hu.hasFDerivAt.comp_hasDerivAt 0 (hL 0))).sub ((hasDerivAt_id' 0).const_mul (2*b))
    change HasDerivAt G _ 0 at hy
    rw [h₁.deriv_eq,hy.deriv,hz,mul_one]
    change 0 < D v (D v f) z - D v (D v g) z - 2*b
    unfold b
    linarith only [hb]
  have hm := isLocalMin_of_deriv_deriv_pos h₃ h₂ ha.self_of_nhds.continuousAt
  obtain ⟨t,⟨ht,hf'⟩,hg'⟩ := (hh.and_eventually hm).exists
  have heq : F 0 = 0 := by simp [F,hz,he]
  change F 0 ≤ F t at hg'
  rw [heq] at hg'
  change 0 ≤ f (z + t • v) - g (z + t • v) - b * t^2 at hg'
  linarith only [hg',hf',mul_pos hpos (sq_pos_of_ne_zero ht)]

end
end ZilberPink.Energy.Dirichlet.TraceDistance
