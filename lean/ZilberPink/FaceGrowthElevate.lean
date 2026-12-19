import ZilberPink.FaceGrowthPencil
import ZilberPink.StringGrowthUpperTransfer

/-! # Uniform propagation when face weight filtrations coincide -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix Filter NormedSpace Set WeightEstimate

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {D : Chains (generator N (index 1))}

theorem CommonWeights.elevate (hc : CommonWeights N D) (hn : Logs N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Finset (Fin k)), I.Nonempty → ∀ {h : ℂ → Mat r},
      Shift w a Q h (exp (face N I)) → ∀ {s L : ℝ}, 1 < s → 0 ≤ L →
      (∀ x : ℂ, x.im = s → |x.re| ≤ 1 → D.Upper w a Q (h x) s L) →
      ∀ z : ℂ, s ≤ z.im → |z.re| ≤ 1 → D.Upper w a Q (h z) z.im (C*L) := by
  have aux (I : {I : Finset (Fin k) // I.Nonempty}) :
      ∃ C : ℝ, 0 < C ∧ ∀ {h : ℂ → Mat r}, Shift w a Q h (exp (face N I.val)) → ∀ {s L : ℝ}, 1 < s → 0 ≤ L →
        (∀ x : ℂ, x.im = s → |x.re| ≤ 1 → D.Upper w a Q (h x) s L) →
        ∀ z : ℂ, s ≤ z.im → |z.re| ≤ 1 → D.Upper w a Q (h z) z.im (C*L) := by
    obtain ⟨E,hE⟩ := hc I.val I.property
    obtain ⟨c,hc,h₁⟩ := E.upper_transfer D (nilpotent_generator hn.commute hn.nilp _)
      (hn.rational_ray _ (starRingAut (R := ℂ))) (fun j => (hE j).le) (K := 1) le_rfl
    obtain ⟨b,hb,h₂⟩ := D.upper_comparison E (hn.rational_ray _ (starRingAut (R := ℂ))) (fun j => (hE j).ge)
    refine ⟨b*c,mul_pos hb hc,?_⟩
    intro h hh s L hs hL hf z hz hk
    rw [mul_assoc]
    exact h₂ (hh.horizontal _ ((zero_lt_one.trans hs).trans_le hz)).1 (hs.le.trans hz) (mul_nonneg hc.le hL) (h₁ hh hs hL hf z hz hk)
  choose c hc hg using aux
  obtain ⟨C,hC⟩ := (finite_range c).bddAbove
  refine ⟨max C 1,le_max_right ..,?_⟩
  intro I hi h hh s L hs hL hf z hz hk v hv
  exact (hg ⟨I,hi⟩ hh hs hL hf z hz hk v hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((hC (mem_range_self _)).trans (le_max_left ..)) hL)
    (D.normSq_nonneg ((zero_lt_one.trans hs).le.trans hz) _))

end ZilberPink.Coordinates.JointCusp
