import ZilberPink.ADBFirst
import ZilberPink.ADBVanishing

/-!
# Two filtrations on the real matrix coordinates
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

theorem real_of_change (e : RationalChange r) : bar e.l = e.l := by
  change e.l.map (starRingEnd ℂ) = _
  ext i j
  obtain ⟨q,hq⟩ := e.l_rat i j
  simp [← hq]

theorem bar_mul (A B : Mat r) : bar (A*B) = bar A * bar B := Matrix.map_mul

theorem bar_smul (A : Mat r) (z : ℂ) : bar (z • A) = star z • bar A := by
  ext i j
  exact map_mul (starRingEnd ℂ) z (A i j)

theorem entry_im {T : Mat r} (h : bar T = T) (s : E.Idx F) : (E.entry F s T).im = 0 := by
  have hh : star (E.entry F s T) = E.entry F s T := (E.entry_real F s T).trans (congrArg _ h)
  have ht := congrArg Complex.im hh
  change -(E.entry F s T).im = (E.entry F s T).im at ht
  linarith

theorem bar_diff {T : Mat r} (h : bar T = T) (z t : ℂ) :
    bar (E.diff F T z t) = E.diff F T (star z) (star t) := by
  simp only [diff,map_sub,bar_smul,bar_mul,h,show bar E.N = E.N from E.rel.n.1,
    show bar F.N = F.N from F.rel.n.1]

theorem diff_sub (A B : Mat r) (z t : ℂ) :
    E.diff F (A-B) z t = E.diff F A z t - E.diff F B z t := by
  simp only [diff,sub_mul,mul_sub,smul_sub]
  abel

theorem diff_sup {T : Mat r} {k : ℤ} (h : T ∈ E.filt F 0 ⊔ E.weight F k) (z t : ℂ) :
    E.diff F T z t ∈ E.filt F (-1) ⊔ E.weight F (k-1) := by
  obtain ⟨U,hu,V,hv,rfl⟩ := Submodule.mem_sup.mp h
  rw [show E.diff F (U+V) z t = E.diff F U z t + E.diff F V z t by
    simp only [diff,add_mul,mul_add,smul_add]
    abel]
  exact Submodule.add_mem_sup (E.diff_filt F hu z t) (E.mono F (by omega) (E.diff_weight F hv z t))

theorem leading_nonzero (h : E.N ≠ 0) : E.N ∉ E.weight E (-3) := by
  intro hw
  have hd (d : ℕ) : E.N ∈ E.weight E (-3-d) := by
    induction d with
    | zero => simpa using hw
    | succ d ih =>
      rw [show -3-(↑(d+1):ℤ) = -3-d-1 by omega]
      exact E.opposed E ih (Submodule.mem_sup_left E.n_filt)
        (show E.N.map (starRingEnd ℂ) ∈ E.filt E (-1) ⊔ _ from
          E.rel.n.1.symm ▸ Submodule.mem_sup_left E.n_filt) (by omega)
  obtain ⟨d,hh⟩ := E.exists_depth E
  have he := E.mono E (show -3-(d:ℤ) ≤ -(d:ℤ)-1 by omega) (hd d)
  rw [hh,Submodule.mem_bot] at he
  exact h he

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
