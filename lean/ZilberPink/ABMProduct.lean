import ZilberPink.WeilTransport
import ZilberPink.ZMHarmonic
import ZilberPink.ZMHalfplane

/-!
# Simultaneous comparison on a product of upper half-planes

Compare one coordinate at a time. The point obtained at
the end lies in a fixed product of compact interior disks.
-/

namespace ZilberPink.Coordinates.HalfplaneProduct

open Filter Set PuncturedLine
open scoped Topology
noncomputable section

variable {k : ℕ}

def upper (k : ℕ) : Set (Vec k) := {z | ∀ i, 0 < (z i).im}

def anchors (k : ℕ) : Set (Vec k) := {z | ∀ i, z i ∈ anchorBall}

theorem anchors_upper : anchors k ⊆ upper k := fun _ hz i => anchorBall_upper (hz i)

theorem compact_anchors : IsCompact (anchors k) := isCompact_pi_infinite fun _ => anchorBall_compact

theorem update_upper {z : Vec k} (hz : z ∈ upper k) (i : Fin k) {w : ℂ} (hw : 0 < w.im) :
    Function.update z i w ∈ upper k := by
  intro j
  by_cases h : j = i
  · subst j
    rwa [Function.update_self]
  rw [Function.update_of_ne h]
  exact hz j

theorem product_bound {u : Vec k → ℝ} (hn : ∀ z ∈ upper k, u z < 0)
    (h : ∀ z ∈ upper k, ∀ i t, 0 < t.im → ContinuousAt (u ∘ Function.update z i) t ∧
      MaximumGerm (u ∘ Function.update z i) t)
    (z : Vec k) (hz : ∀ i, 1 ≤ (z i).im) :
    ∃ w ∈ anchors k, -u w ≤ (-u z) * (8 * (1+‖z‖)^2)^k := by
  let B := 8 * (1+‖z‖)^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hu (s : Finset (Fin k)) : ∃ w ∈ upper k, (∀ i ∈ s, w i ∈ anchorBall) ∧
      (∀ i ∉ s, w i = z i) ∧ -u w ≤ (-u z) * B^s.card := by
    induction s using Finset.induction_on with
    | empty => exact ⟨z,fun i => zero_lt_one.trans_le (hz i),by simp,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨w,hw,hs,hs',hb⟩ := ih
      have he := hs' i hi
      obtain ⟨a,ha,hv⟩ := bound_at_height (fun t ht => (h w hw i t ht).1)
        (fun t ht => hn _ (update_upper hw i ht)) (fun t ht => (h w hw i t ht).2)
        (w i) (he.symm ▸ hz i)
      simp only [Function.comp_apply,Function.update_eq_self] at hv
      refine ⟨_,update_upper hw i (anchorBall_upper ha),?_,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [Function.update_self]
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact hs _ hj
      · intro j hj
        simp only [Finset.mem_insert,not_or] at hj
        rw [Function.update_of_ne hj.1,hs' _ hj.2]
      rw [Finset.card_insert_of_notMem hi,pow_succ,← mul_assoc]
      have hle : 8*(1+‖w i‖)^2 ≤ B := by
        rw [he]
        unfold B
        gcongr
        exact norm_le_pi_norm _ _
      exact hv.trans ((mul_le_mul_of_nonneg_left hle (neg_nonneg.mpr (hn _ hw).le)).trans
        (mul_le_mul_of_nonneg_right hb hB))
  obtain ⟨w,_,hw,_,hb⟩ := hu Finset.univ
  exact ⟨w,fun i => hw i (Finset.mem_univ _),by simpa only [Finset.card_univ,Fintype.card_fin] using hb⟩

end
end ZilberPink.Coordinates.HalfplaneProduct
