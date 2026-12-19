import ZilberPink.YWWalk
import ZilberPink.YXInterval
import ZilberPink.YXLine

/-!
# Bounding the change of the relaxed scalar average on a single segment
-/

namespace ZilberPink.Energy.Cut

open Set MeasureTheory Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {P : Finset ℂ} {ρ : F →* Mat r} {M : FlatMetric X ρ}
    (A : M.Grid P) (f : LogField X ρ) {e : ℝ} {R ε : ℝ} {u w : Ω}

theorem Line.log_estimate (h : Line X P R ε u w) (he : X.base = (P : Set ℂ)ᶜ)
    (hn : P.Nonempty) (hr : ∀ p ∈ P, ‖p‖ ≤ R) (hp : 0 < ε)
    (hi : f.Bounded (core P R ε) e) {v : Vec r} (hv : v ≠ 0) :
    |f.mean (A.lift u) v - f.mean (A.lift w) v| ≤
      256 * segmentCount P.card R ε * Real.sqrt e := by
  obtain ⟨γ, a, b, ha, hb, rfl, rfl, hγ, hs, hd⟩ := h
  have ht (s t : ℝ) (h₁ : |s| ≤ R) (h₂ : |t| ≤ R) (hle : s ≤ t) :
      |f.mean (A.lift (γ s)) v - f.mean (A.lift (γ t)) v| ≤
        256 * segmentCount P.card R ε * Real.sqrt e := by
    have hu : Icc s t ⊆ Icc (-R) R := Icc_subset_Icc (abs_le.mp h₁).1 (abs_le.mp h₂).2
    have hz : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
    have hlen : t - s ≤ 2 * R := by linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2]
    obtain ⟨B, hB, hU, hN⟩ := segment_disks hn hr hp hle hlen (hz.comp_continuousOn (hγ.mono hu))
      (fun x hx => hs x (hu hx)) (fun x hx y hy => hd x (hu hx) y (hu hy))
    have hb' := A.log_walk f B (hγ.mono hu) (fun x _ => congrFun hB x) hU (he.symm ▸ core_avoids hp) hi hv
    exact hb'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num))
      (Real.sqrt_nonneg _))
  rcases le_total a b with h | h
  · exact ht a b ha hb h
  rw [abs_sub_comm]
  exact ht b a hb ha h

end ZilberPink.Energy.Cut
