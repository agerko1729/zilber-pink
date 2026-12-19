import ZilberPink.ABREvaluation

/-!
# Exponential base independent of polynomial degree

The comparison holds for all gauges realizing the quotient,
including on any smaller group than that of the frame.
-/

namespace ZilberPink.Coordinates.Jets

open Tensor
noncomputable section

variable {r d : ℕ} {G : Set (Mat r)}

def BoundedGauge (e : PolynomialGauge G d) (hG : 1 ∈ G) (T : ℝ) : Prop :=
  (∀ i, ‖e (monomialOn G d i)‖ ≤ T) ∧
    (∀ p : groupPolynomials G d, ‖p.val ⟨1,hG⟩‖ ≤ T * ‖e p‖)

theorem BoundedGauge.mono {e : PolynomialGauge G d} {hG : 1 ∈ G} {A B : ℝ}
    (h : BoundedGauge e hG A) (hb : A ≤ B) : BoundedGauge e hG B :=
  ⟨fun i => (h.1 i).trans hb,fun p => (h.2 p).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

theorem gauge_growth (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w a (B : Mat r), Polarized w a Q B → ∀ U : ℝ, 1 ≤ U →
      (∀ i, (weilForm w a Q B i i).re ≤ U) → ∀ (G : Set (Mat r)) (hG : 1 ∈ G)
        (d : ℕ) (e : PolynomialGauge G d), QuotientGauge w a Q B e →
          BoundedGauge e hG ((C * U^5)^d) := by
  obtain ⟨C,hC,h⟩ := weilLength_comparison Q
  have hr : 1 ≤ (r+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨(r+1)*C^5,one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hC),
    fun w a B hB U hU hd G hG d e he => ?_⟩
  let T := (C*U)^(d*1*5)
  have hT : 0 ≤ T := by unfold T; positivity
  obtain ⟨hm,hv⟩ := he.bounds hG hT (h w a B hB U hU hd d 1)
  have hh : ((r+1:ℝ)*C^5*U^5)^d = (r+1:ℝ)^d * T := by
    rw [mul_assoc,← mul_pow,mul_pow,← pow_mul]
    simp only [T,mul_one,Nat.mul_comm d 5]
  rw [hh]
  exact ⟨fun i => (hm i).trans (le_mul_of_one_le_left hT (one_le_pow₀ hr)),hv⟩

end
end ZilberPink.Coordinates.Jets
