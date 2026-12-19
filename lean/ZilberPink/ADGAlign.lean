import ZilberPink.ADGLeading
import ZilberPink.ADGSmall
import ZilberPink.ADFInverse

/-!
# Alignment at two matched ends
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

theorem Match.align (hn : F.N ≠ 0) {b : ℝ} (hb : 0 < b)
    (hr : Tendsto (fun i => y (t i)/y (s i)) (l:Filter α) (𝓝 b)) :
    ∃ c, Tendsto (fun i => logCoord (s i)-(↑b⁻¹:ℂ)*logCoord (t i)) (l:Filter α) (𝓝 c) := by
  have H := h.tests hb hr
  obtain ⟨hw,hb'⟩ := h.comparable_weight hb hr
  obtain ⟨i,⟨hi,hT⟩,hS⟩ := (((H.coarse hw hb').and hw).and (h.inverse_weight hb hr)).exists
  obtain ⟨j,hj,hn⟩ := E.exists_lead F (e i).lv hS hn
  obtain ⟨d,hd⟩ := H.leading_limit hT (real_of_change (e i)) hi j hj
  have hB : (E.entry F j (F.N*(e i).l)).re ≠ 0 := by
    intro he
    apply hn
    apply Complex.ext he
    exact E.entry_im F (by rw [bar_mul,real_of_change,show bar F.N = F.N from F.rel.n.1]) j
  exact align_heights hb.ne' hB (y_large h.right) hr (fun x => logCoord_re (t x)) (fun x => logCoord_re (s x)) hd

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
