import ZilberPink.YXCore
import ZilberPink.YDReciprocal

/-!
# Disk counts on a segment separated from finitely many punctures
-/

namespace ZilberPink.Energy.Cut

open Set Metric MeasureTheory

noncomputable def segmentCount (q : ℕ) (R ε : ℝ) : ℝ :=
  1 + 1800 * q * Real.log ((ε + 2 * R) / ε)

theorem segmentCount_nonneg (q : ℕ) {R ε : ℝ} (hr : 0 ≤ R) (he : 0 < ε) :
    0 ≤ segmentCount q R ε := by
  have hh : 1 ≤ (ε + 2 * R) / ε := (le_div_iff₀ he).mpr (by linarith)
  have hl := Real.log_nonneg hh
  unfold segmentCount
  positivity

variable {P : Finset ℂ} {R ε a b : ℝ} {f : ℝ → ℂ}

theorem segment_disks (hn : P.Nonempty) (hr : ∀ p ∈ P, ‖p‖ ≤ R) (he : 0 < ε)
    (hle : a ≤ b) (hL : b - a ≤ 2 * R) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, ‖f x‖ ≤ 2 * R ∧ ∀ p ∈ P, ε ≤ dist (f x) p)
    (hd : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist (f u) (f v) = |u - v|) :
    ∃ B : PathDisks a b, B.D = Disk.avoiding P (1 / 100) ∘ f ∧
      (∀ u ∈ Icc a b, (B.D u).region ⊆ core P R ε) ∧
      3 * B.cost b + 1 ≤ segmentCount P.card R ε := by
  have hm : MapsTo f (Icc a b) (P : Set ℂ)ᶜ := by
    intro t ht hp
    have hk := (h t ht).2 _ hp
    rw [dist_self] at hk
    exact he.not_ge hk
  have hs (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      dist (f v) (f u) ≤ ∫ _ in u..v, (1 : ℝ) := by
    rw [hd v ⟨hu.trans huv, hv⟩ u ⟨hu, huv.trans hv⟩, abs_of_nonneg (sub_nonneg.mpr huv)]
    simp
  obtain ⟨B, hB, _, _, hC⟩ := PathDisks.exists_avoiding hle hf P.finite_toSet.isClosed hn hm
    (by norm_num : (1 / 100 : ℝ) ∈ Ioo 0 1) intervalIntegrable_const (fun _ _ => zero_le_one) hs
  refine ⟨B, hB, fun u hu => ?_, ?_⟩
  · rw [hB, Function.comp_apply]
    exact disk_core hn hr he (h u hu).1 (h u hu).2 (by norm_num) (by norm_num)
  have ht := inv_infDist_integral_le hle hf (fun u hu v hv => (hd u hu v hv).ge) hn he
    (fun x hx => infDist_lower hn (h x hx).2)
  have hl : Real.log ((ε + (b - a)) / ε) ≤ Real.log ((ε + 2 * R) / ε) := by
    apply Real.log_le_log (div_pos (add_pos_of_pos_of_nonneg he (sub_nonneg.mpr hle)) he)
    gcongr
  have hk := ht.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  simp only [one_div, inv_inv] at hC
  rw [hC, segmentCount]
  linarith only [hk]

end ZilberPink.Energy.Cut
