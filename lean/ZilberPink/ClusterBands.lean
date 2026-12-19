import ZilberPink.ClusterCount
import ZilberPink.ClusterGrowth

/-!
# Estimates on the small annulus and on the unit circle
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

structure Near (m : ℕ) (A : ℝ) (t : ℂ) (r : ℝ) (p : Polynomial ℂ) : Prop where
  degree : p.natDegree ≤ m+2
  coeff : Bounds A 1 p
  root : ∃ y, p.eval y = 0 ∧ ‖y-t‖ ≤ r/8

variable {m N : ℕ} {t : ℂ} {A r : ℝ} {f g a b Q : Polynomial ℂ}
    (h : Majorant (m+2) t A) (hn : 0 < N)
    (hf : Near m A t r f) (hg : Near m A t r g) (ha : ErrorTerm m N A a) (hb : ErrorTerm m N A b)
    (he : Q = model m N t (A^N) + (a*f^N+b*g^N))
include h hn hf hg ha hb he

theorem band (hr : r ≤ 1) : Band Q t r (A^12) N := by
  intro s hs hs' z hz
  have hz' : ‖z‖ ≤ 1+‖t‖ := by linarith [norm_sub_norm_le z t]
  have H (p : Polynomial ℂ) (hp : Near m A t r p) : ‖p.eval z‖ ≤ A^5*s := by
    obtain ⟨y,hy,hy'⟩ := hp.root
    exact small_eval h hp.coeff hp.degree hy (hy'.trans hs) hz.le (hs'.trans hr)
  have hh := norm_bound h hn ha hb he hz' hz.le (H f hf) (H g hg)
  rw [hz,abs_le] at hh
  constructor <;> linarith [norm_nonneg (Q.eval z)]

theorem disk (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖Q.eval z‖ ≤ (A^N)^14 := by
  have hz' : ‖z‖ ≤ 1+‖t‖ := by linarith [norm_nonneg t]
  have hA : 0 < A := h.pos
  have hT : ‖z-t‖ ≤ A := calc
    _ ≤ 1+‖t‖ := (norm_sub_le z t).trans (add_le_add_left hz _)
    _ ≤ _ := (le_self_pow₀ (by linarith [norm_nonneg t]) (by omega : m+2 ≠ 0)).trans h.disk
  have H (p : Polynomial ℂ) (hp : Near m A t r p) : ‖p.eval z‖ ≤ A^5*A := by
    rw [← pow_succ]
    exact (hp.coeff.eval h hp.degree hz').trans (pow_le_pow_right₀ h.one (by decide))
  have hh := (abs_le.mp (norm_bound h hn ha hb he hz' hT (H f hf) (H g hg))).2
  have ht : (A^12*‖z-t‖)^N ≤ (A^12*A)^N := by gcongr
  have hv : (A^12*A)^N = (A^N)^13 := by rw [← pow_succ,pow_right_comm]
  have h₂ : 2*(A^N)^13 ≤ (A^N)^14 := by
    rw [pow_succ' (A^N) 13]
    exact mul_le_mul_of_nonneg_right (by linarith [(times h hn).large]) (by positivity)
  linarith [show 0 ≤ (A^N)^13 by positivity]

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
