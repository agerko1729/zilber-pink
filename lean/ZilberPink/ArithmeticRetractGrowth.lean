import ZilberPink.ArithmeticRetractHorizontal

/-!
# Regularity of rectangular comparisons

This extends the estimates of ACXLogFrame and ACXEnds to
two systems of possibly different ranks.
-/

namespace ZilberPink.Fuchsian.Retract

open Filter Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s u : ℕ} {p : ℂ}

private theorem mul_bound {A : ℂ → Rect r s} {B : ℂ → Rect s u} (ha : PowerBoundAt A p) (hb : PowerBoundAt B p) :
    PowerBoundAt (fun z => A z * B z) p := by
  obtain ⟨n,c,hc⟩ := ha
  obtain ⟨m,d,hd⟩ := hb
  refine ⟨n+m,|c| * |d|,?_⟩
  filter_upwards [hc,hd] with z h k
  calc
    _ ≤ ‖z-p‖^(n+m) * (‖A z‖ * ‖B z‖) := mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (by positivity)
    _ = (‖z-p‖^n * ‖A z‖) * (‖z-p‖^m * ‖B z‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul (h.trans (le_abs_self _)) (k.trans (le_abs_self _)) (by positivity) (abs_nonneg _)

variable {P : Finset ℂ} {A : ℂ → Mat s} {B : ℂ → Mat r} {F : ℂ → Rect r s}

theorem power_bound (ha : LogFrameAt A p) (hb : LogFrameAt B p)
    (h : ∀ᶠ z in 𝓝[≠] p, HasDerivAt F (B z * F z - F z * A z) z) : PowerBoundAt F p := by
  obtain ⟨C,U,a,hC,_,hc⟩ := ha
  obtain ⟨D,V,b,_,hD,hd⟩ := hb
  let G := fun z => D z * F z * (C z)⁻¹
  have he : LogBoundAt G p := by
    refine ⟨b+a,?_⟩
    filter_upwards [h,hc,hd] with z hz h₁ h₂
    have hu := isUnit_iff_ne_zero.mpr h₁.1
    have hg : HasDerivAt G (V z * G z - G z * U z) z := by
      apply (derivative_mul (derivative_mul h₂.2.1 hz) (inverse_derivative h₁.2.1 h₁.1)).congr_deriv
      simp only [G,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc,(C z).mul_nonsing_inv hu,
        (C z).nonsing_inv_mul_cancel_left _ hu,Matrix.mul_one]
      abel
    refine ⟨hg.differentiableAt,?_⟩
    have hh : deriv G z = V z * G z - G z * U z := hg.deriv
    calc
      _ = ‖z-p‖ * ‖V z * G z - G z * U z‖ := congrArg (fun X : Rect r s => ‖z-p‖ * ‖X‖) hh
      _ ≤ ‖z-p‖ * (‖V z‖ * ‖G z‖ + ‖G z‖ * ‖U z‖) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))) (norm_nonneg _)
      _ = (‖z-p‖ * ‖V z‖ + ‖z-p‖ * ‖U z‖) * ‖G z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add h₂.2.2 h₁.2.2) (norm_nonneg _)
  have hg : PowerBoundAt G p := he.power_bound
  obtain ⟨N,K,hK⟩ := mul_bound (mul_bound (powerBoundAt_of_meromorphic hD) hg) (powerBoundAt_of_meromorphic hC)
  refine ⟨N,K,?_⟩
  filter_upwards [hc,hd,hK] with z h₁ h₂ hz
  simpa only [G,Matrix.mul_assoc,(C z).nonsing_inv_mul (isUnit_iff_ne_zero.mpr h₁.1),Matrix.mul_one,
    (D z).nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr h₂.1)] using hz

theorem regular (h : Horizontal P A B F)
    (ha : LogarithmicEnds P A) (hb : LogarithmicEnds P B) : Regular P F := by
  apply regular_of_power_bounds h.analytic
  · intro p hp
    apply power_bound (ha.finite p hp) (hb.finite p hp)
    exact (eventually_off P p).mono (fun z hz => h z hz)
  apply powerBoundInfinity_of_inv
  apply power_bound ha.infinite hb.infinite
  obtain ⟨R,hR⟩ := off_large P
  have hi : ∀ᶠ z : ℂ in 𝓝[≠] 0, R ≤ ‖z⁻¹‖ :=
    (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).eventually (eventually_ge_atTop R)
  filter_upwards [hi,self_mem_nhdsWithin] with z hz hn
  have hh := (h _ (hR _ hz)).scomp z (hasDerivAt_inv hn)
  simpa only [Function.comp_def,atInfinity,smul_sub,Matrix.smul_mul,Matrix.mul_smul] using hh

end
end ZilberPink.Fuchsian.Retract
