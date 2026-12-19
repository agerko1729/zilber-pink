import ZilberPink.ADBRecovery
import ZilberPink.ADBConstant
import ZilberPink.ADBExp

/-!
# Vanishing below the possible weight range

An integral sequence of real maps cannot have weight
below twice its filtration shift and pass even the
approximate untwisted test.
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

variable {c : ℂ} (hc : c ≠ 0) (hi : ∀ᶠ x in (l : Filter α), FixedSpan.Integral (c • X x))
    (hr : ∀ᶠ x in (l : Filter α), bar (X x) = X x)
    {z t : α → ℂ} {p : ℤ} (hf : ModLimit l (fun x => E.twist F (X x) (z x) (t x)) (E.filt F p) 0)
include hc hi hr hf

theorem descend_zero {k : ℤ} (hk : k < p+p) (hw : ∀ᶠ x in (l : Filter α), X x ∈ E.weight F k) :
    ∀ᶠ x in (l : Filter α), X x ∈ E.weight F (k-1) := by
  let U := E.filt F p ⊔ E.weight F (k-1)
  have hU : ModLimit l X U 0 := (hf.mono le_sup_left).congr <| hw.mono fun x h =>
    Submodule.mem_sup_right (E.mono F (by omega) (E.twist_lower F h (z x) (t x)))
  have hU' : ModLimit l (bar ∘ X) U 0 := hU.congr <| hr.mono fun _ he => by simp [he]
  have he (s : E.Idx F) : ∀ᶠ x in (l : Filter α), k-1 < E.degree F s → E.entry F s (X x) = 0 := by
    by_cases hs : k ≤ E.degree F s
    · obtain ⟨a,ha,hh⟩ := E.recover F hk s hs hw hU hU'
      rw [ha rfl rfl] at hh
      exact (E.constant_of_tendsto F hc hi s hh).mono fun _ h _ => h
    exact .of_forall fun _ ht => by omega
  exact (eventually_all.mpr he).mono fun x hx => (E.weight_iff F _ _).mpr hx

theorem vanish {k : ℤ} (hk : k < p+p) (hw : ∀ᶠ x in (l : Filter α), X x ∈ E.weight F k) :
    ∀ᶠ x in (l : Filter α), X x = 0 := by
  have hd (d : ℕ) : ∀ᶠ x in (l : Filter α), X x ∈ E.weight F (k-d) := by
    induction d with
    | zero => simpa using hw
    | succ d ih =>
      rw [show k-(↑(d+1):ℤ) = k-d-1 by omega]
      exact E.descend_zero F hc hi hr hf (by omega) ih
  obtain ⟨d,hh⟩ := E.exists_depth F
  filter_upwards [hd (k.natAbs+d+1)] with x hx
  have ht := E.mono F (show k-↑(k.natAbs+d+1) ≤ -(d:ℤ)-1 by omega) hx
  rwa [hh,Submodule.mem_bot] at ht

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
