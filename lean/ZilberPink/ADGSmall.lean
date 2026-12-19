import ZilberPink.ADEReturn
import ZilberPink.ADEWeights
import ZilberPink.ADGCoarse

/-!
# One logarithmic height cannot dominate the other at two escaping ends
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

theorem Match.eq_zero_of_small (hr : Tendsto (fun i => y (t i)/y (s i)) (l:Filter α) (𝓝 0)) :
    F.N = 0 := by
  obtain ⟨d,hd,hi⟩ := h.return_integral
  obtain ⟨U,hu,hv⟩ := h.small_error hr
  have hm : ModLimit l (fun i => E.twist E (F.R (e i)) (logCoord (t i)) (logCoord (t i)))
      (E.filt E (-1)) 0 := ModLimit.of_error U hu hv
  obtain ⟨i,hh⟩ := (E.vanish E hd hi (.of_forall fun i => F.return_real (e i)) hm (by norm_num)
    (h.small_weight hr)).exists
  have ht := congrArg (fun T => (e i).l * T * (e i).v) hh
  simp only [R,← mul_assoc,(e i).lv,one_mul,mul_zero,zero_mul] at ht
  rwa [mul_assoc,(e i).lv,mul_one] at ht

theorem Match.tests {b : ℝ} (hb : 0 < b) (hr : Tendsto (fun i => y (t i)/y (s i)) (l:Filter α) (𝓝 b)) :
    E.Tests F l (fun i => (e i).l) (logCoord ∘ t) (logCoord ∘ s) := by
  obtain ⟨U,hu,hv⟩ := h.comparable_error hb hr
  exact ⟨h.integral.mono fun _ ht => by rw [one_smul]; exact ht.1,
    .of_forall fun i => real_of_change (e i), ModLimit.of_error U hu hv⟩

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
