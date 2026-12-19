import ZilberPink.ACXInverse
import Mathlib.Analysis.Meromorphic.Basic

/-!
# Meromorphic changes of frame at a deleted point

A comparison need not obey a logarithmic equation in its
original coordinates. One logarithmic frame for each of the
two connections suffices.
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {p : ℂ} {A B F : ℂ → Mat r}

theorem powerBoundAt_of_meromorphic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (h : MeromorphicAt f p) : PowerBoundAt f p := by
  obtain ⟨n,hn⟩ := h
  have he := hn.continuousAt.norm.eventually_lt_const (lt_add_one _)
  refine ⟨n,‖(p-p)^n • f p‖+1,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
  simpa only [norm_smul,norm_pow] using hz.le

theorem PowerBoundAt.mul (ha : PowerBoundAt A p) (hb : PowerBoundAt B p) :
    PowerBoundAt (fun z => A z * B z) p := by
  obtain ⟨n,c,hc⟩ := ha
  obtain ⟨m,d,hd⟩ := hb
  refine ⟨n+m,|c| * |d|,?_⟩
  filter_upwards [hc,hd] with z h k
  calc
    _ ≤ ‖z-p‖^(n+m) * (‖A z‖ * ‖B z‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
    _ = (‖z-p‖^n * ‖A z‖) * (‖z-p‖^m * ‖B z‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul (h.trans (le_abs_self _)) (k.trans (le_abs_self _)) (by positivity) (abs_nonneg _)

/-- A meromorphic change of coordinates to a bounded logarithmic coefficient. -/
def LogFrameAt (A : ℂ → Mat r) (p : ℂ) : Prop :=
  ∃ (C T : ℂ → Mat r) (K : ℝ), MeromorphicAt C p ∧ MeromorphicAt (fun z => (C z)⁻¹) p ∧
    ∀ᶠ z in 𝓝[≠] p, (C z).det ≠ 0 ∧ HasDerivAt C (T z * C z - C z * A z) z ∧ ‖z-p‖ * ‖T z‖ ≤ K

theorem logFrameAt_of_bound {K : ℝ} (h : ∀ᶠ z in 𝓝[≠] p, ‖z-p‖ * ‖A z‖ ≤ K) : LogFrameAt A p := by
  refine ⟨fun _ => 1,A,K,MeromorphicAt.const _ _,MeromorphicAt.const _ _,?_⟩
  filter_upwards [h] with z hz
  refine ⟨by simp,?_,hz⟩
  simpa only [mul_one,one_mul,sub_self] using hasDerivAt_const z (1 : Mat r)

theorem powerBoundAt_of_logFrames (ha : LogFrameAt A p) (hb : LogFrameAt B p)
    (h : ∀ᶠ z in 𝓝[≠] p, HasDerivAt F (B z * F z - F z * A z) z) : PowerBoundAt F p := by
  obtain ⟨C,U,a,hC,_,hc⟩ := ha
  obtain ⟨D,V,b,_,hD,hd⟩ := hb
  let G := fun z => D z * F z * (C z)⁻¹
  have he : LogBoundAt G p := by
    refine ⟨b+a,?_⟩
    filter_upwards [h,hc,hd] with z hz h₁ h₂
    have hu := isUnit_iff_ne_zero.mpr h₁.1
    have hg : HasDerivAt G (V z * G z - G z * U z) z := by
      apply ((h₂.2.1.fun_mul hz).fun_mul (inverse_derivative h₁.2.1 h₁.1)).congr_deriv
      simp only [G,mul_sub,sub_mul,add_mul,neg_mul,mul_neg,mul_assoc,(C z).mul_nonsing_inv hu,
        (C z).nonsing_inv_mul_cancel_left _ hu,mul_one]
      abel
    refine ⟨hg.differentiableAt,?_⟩
    have hh : deriv G z = V z * G z - G z * U z := hg.deriv
    calc
      _ = ‖z-p‖ * ‖V z * G z - G z * U z‖ := congrArg (fun X : Mat r => ‖z-p‖ * ‖X‖) hh
      _ ≤ ‖z-p‖ * (‖V z‖ * ‖G z‖ + ‖G z‖ * ‖U z‖) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_nonneg _)
      _ = (‖z-p‖ * ‖V z‖ + ‖z-p‖ * ‖U z‖) * ‖G z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add h₂.2.2 h₁.2.2) (norm_nonneg _)
  have hg : PowerBoundAt G p := he.power_bound
  obtain ⟨N,K,hK⟩ := ((powerBoundAt_of_meromorphic hD).mul hg).mul (powerBoundAt_of_meromorphic hC)
  refine ⟨N,K,?_⟩
  filter_upwards [hc,hd,hK] with z h₁ h₂ hz
  simpa only [G,mul_assoc,(C z).nonsing_inv_mul (isUnit_iff_ne_zero.mpr h₁.1),mul_one,
    (D z).nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr h₂.1)] using hz

end ZilberPink.Fuchsian
