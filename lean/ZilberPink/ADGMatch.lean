import ZilberPink.ADGAlign
import ZilberPink.ADGDepth

/-!
# Rigidity for a matching pair of escaping disk periods
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

variable {E F} {t s : α → ℂ} {e : α → RationalChange r}
    (h : E.Match F (l:Filter α) t s e)
include h

theorem Match.of_comparable (_hE : E.N ≠ 0) (hF : F.N ≠ 0) {a : ℝ} (ha : 0 < a)
    (hr : Tendsto (fun i => y (t i) / y (s i)) (l:Filter α) (𝓝 a)) :
    ∃ e₀ : RationalChange r, ∃ C : ℝ, e₀.l * E.N = (↑a:ℂ)⁻¹ • (F.N * e₀.l) ∧
      ∀ᶠ i in (l:Filter α), e i = e₀ ∧ ‖logCoord (s i) - (↑a:ℂ)⁻¹ * logCoord (t i)‖ ≤ C := by
  obtain ⟨b,hb⟩ := h.align hF ha hr
  obtain ⟨hw,hx⟩ := h.comparable_weight ha hr
  obtain ⟨A,hA,he⟩ := (h.tests ha hr).rigid hb (y_large h.left) hw hx
  obtain ⟨i,hi⟩ := he.exists
  rw [Complex.ofReal_inv] at hb hA
  refine ⟨e i,‖b‖+1,hi.symm ▸ hA,?_⟩
  filter_upwards [he,hb.norm.eventually (eventually_le_nhds (lt_add_one ‖b‖))] with j hj hv
  exact ⟨RationalChange.eq_of_left_eq (hj.trans hi.symm),hv⟩

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
