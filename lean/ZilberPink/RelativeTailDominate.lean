import ZilberPink.RelativeTailSplit

/-!
# Passing uniform quadratic tails to shorter segments and mixtures
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable (P Q : Law)

def Dominated : Prop := ∀ s : ℝ, 0 ≤ s → P.firstAbove s ≤ Q.firstAbove s

theorem firstAbove_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ P.firstAbove s := by
  rw [firstAbove,← residual_integral_eq _ hs]
  exact integral_nonneg fun x => (residual_bounds hs x).1

theorem firstAbove_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P.firstAbove t ≤ P.firstAbove s := by
  rw [firstAbove,firstAbove,← residual_integral_eq _ hs,← residual_integral_eq _ (hs.trans hst)]
  exact integral_mono (P.residual_integrable (hs.trans hst)) (P.residual_integrable hs)
    (fun _ => max_le_max (sub_le_sub_left hst _) le_rfl)

theorem Dominated.split (h : Dominated P Q) : SplitTest P Q Q := fun _ _ hs ht =>
  (h _ (add_nonneg hs ht)).trans ((Q.firstAbove_anti hs (le_add_of_nonneg_right ht)).trans
    (le_add_of_nonneg_right (Q.firstAbove_nonneg ht)))

variable {I : Type*} {l : Filter I} {A B : I → Law}

theorem smallTails_of_dominated (h : ∀ᶠ i in l, Dominated (A i) (B i))
    (hb : SmallTails l B) : SmallTails l A :=
  smallTails_of_split (h.mono fun _ hi => hi.split _ _) hb hb

theorem smallTails_const : SmallTails l (fun _ => P) := by
  intro ε hε
  obtain ⟨u,hu⟩ := ((P.secondAbove_zero_limit.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  refine ⟨2*u,Eventually.of_forall fun _ => ?_⟩
  change P.secondAbove u < ε/4 at hu
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hu,P.quadraticTail_le_above (s := u) (by positivity)]

end
end ZilberPink.Transport.Law
