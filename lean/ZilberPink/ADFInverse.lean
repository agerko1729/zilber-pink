import ZilberPink.ADEWeights

/-! # Reversing a comparison of two marked ends -/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter Matrix
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {α : Type}
    {E F : GradedEnd w a} {l : Filter α} {t s : α → ℂ} {e : α → RationalChange r}

theorem Match.symm (h : E.Match F l t s e) : F.Match E l s t (fun i => (e i)⁻¹) := by
  obtain ⟨Q,A,H,B,K,ha,hb,he⟩ := h.disks
  refine ⟨h.right,h.left,Q,B,K,A,H,hb,ha,?_⟩
  filter_upwards [he] with i hi
  refine ⟨⟨hi.1.2,hi.1.1⟩,fun u v => ?_,fun p => (e i).reverse_image (hi.2.2 p)⟩
  change pairing Q ((e i).v.mulVec u) ((e i).v.mulVec v) = _
  rw [← hi.2.1 ((e i).v.mulVec u) ((e i).v.mulVec v),mulVec_mulVec,mulVec_mulVec,
    (e i).lv,one_mulVec,one_mulVec]

theorem ratio_inv {c : ℝ} (hc : 0 < c) (hr : Tendsto (fun i => y (t i) / y (s i)) l (𝓝 c)) :
    Tendsto (fun i => y (s i) / y (t i)) l (𝓝 c⁻¹) := by
  simpa only [inv_div] using hr.inv₀ hc.ne'

theorem Match.inverse_weight {L : Ultrafilter α} (h : E.Match F (L:Filter α) t s e) {c : ℝ} (hc : 0 < c)
    (hr : Tendsto (fun i => y (t i) / y (s i)) (L:Filter α) (𝓝 c)) :
    ∀ᶠ i in (L:Filter α), (e i).v ∈ F.weight E 0 :=
  (h.symm.comparable_weight (inv_pos.mpr hc) (ratio_inv hc hr)).1

end ZilberPink.Coordinates.SplitLimit.GradedEnd
