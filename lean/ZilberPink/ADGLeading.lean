import ZilberPink.ADGExpand
import ZilberPink.ADGSlope

/-!
# A nonzero graded logarithm determines the relative speed of the two disks
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

variable {z t : α → ℂ} {T : Mat r}

theorem exists_lead {S : Mat r} (hi : T*S = 1) (hs : S ∈ F.weight E 0) (hn : F.N ≠ 0) :
    ∃ s, -2 ≤ E.degree F s ∧ E.entry F s (F.N*T) ≠ 0 := by
  by_contra! he
  have hw : F.N*T ∈ E.weight F (-3) := (E.weight_iff F _ _).mpr fun s hs => he s (by omega)
  have hd := F.weight_mul E hw hs
  rw [mul_assoc,hi,mul_one,zero_add] at hd
  exact F.leading_nonzero hn hd

variable {E F} (h : E.Tests F l X z t)
include h

theorem Tests.leading_limit (ht : T ∈ E.weight F 0) (hr : bar T = T)
    (hw : ∀ᶠ x in (l:Filter α), X x-T ∈ E.weight F (-2))
    (s : E.Idx F) (hs : -2 ≤ E.degree F s) :
    ∃ d, Tendsto (fun x => (z x).im * (E.entry F s (T*E.N)).re -
      (t x).im * (E.entry F s (F.N*T)).re) (l:Filter α) (𝓝 d) := by
  let D := fun x => E.diff F T (z x) (t x)
  have hd (x) : D x ∈ E.weight F (-2) := E.diff_weight F ht _ _
  obtain ⟨hT,hf⟩ := h.expand_limit hw (B := T) tendsto_const_nhds
    (fun x => E.mono F (by norm_num) (E.twist_first F (hd x))) hd
  let Y := fun x => X x-T+D x
  let W := E.filt F (-1) ⊔ E.weight F (-3)
  have hy : ∀ᶠ x in (l:Filter α), Y x ∈ E.weight F (-2) :=
    hw.mono fun x hx => (E.weight F _).add_mem hx (hd x)
  have hc : ∀ᶠ x in (l:Filter α), Y x - bar (Y x) ∈ W := by
    filter_upwards [h.real] with x hx
    simp only [Y,D,map_add,map_sub,hx,hr,E.bar_diff F hr,add_sub_add_left_eq_sub]
    exact W.sub_mem (E.diff_sup F hT _ _) (E.diff_sup F hT _ _)
  obtain ⟨b,hb⟩ := E.recover_sum F le_rfl hy hf hc s hs
  refine ⟨b.im,((Complex.continuous_im.tendsto b).comp hb).congr' ?_⟩
  have hU : bar (T*E.N) = T*E.N := by rw [bar_mul,hr,show bar E.N = E.N from E.rel.n.1]
  have hV : bar (F.N*T) = F.N*T := by rw [bar_mul,hr,show bar F.N = F.N from F.rel.n.1]
  filter_upwards [h.real] with x hx
  simp only [Function.comp_apply,Y,D,diff,map_sub,map_add,map_smul,smul_eq_mul,Complex.sub_im,
    Complex.add_im,Complex.mul_im,E.entry_im F hr,E.entry_im F hx,E.entry_im F hU,E.entry_im F hV,
    sub_self,mul_zero,zero_add]

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
