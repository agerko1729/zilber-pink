import ZilberPink.MovingTestRecovery

/-!
# Stabilization with errors relative to the individual weight quotients

Absolute convergence of all Hodge tests is unnecessary.
The error on each quotient may be small relative to the
size of the vector in that quotient.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Filter Set
open scoped Topology

variable {I α : Type} [Fintype I] (D : Model I) {l : Ultrafilter α}
    {u : α → Space I} {z : α → ℂ} {m j : ℕ}

private theorem absorb {f : Filter α} {x y : α → Space I}
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in f, ‖x t‖ ≤ ε * (1+‖y t‖))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᶠ t in f, ‖y t‖ ≤ C * (1+‖x t‖)) :
    Tendsto x f (𝓝 0) := by
  have hc : 0 < 2*(1+C) := by positivity
  have hs : ∀ᶠ t in f, ‖x t‖ ≤ 1 := by
    filter_upwards [hp (1/(2*(1+C))) (one_div_pos.mpr hc),hb] with t ht ht'
    rw [one_div_mul_eq_div,le_div_iff₀ hc] at ht
    by_contra h
    nlinarith only [ht,ht',not_le.mp h,hC]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hp (ε/(2*(1+C))) (div_pos hε hc),hb,hs] with t ht ht' hs
  rw [dist_zero_right]
  refine ht.trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc]
  exact mul_lt_mul_of_pos_left (by nlinarith only [ht',hs,hC]) hε

private theorem constant_layer (hj : j ≤ D.d)
    (hu : ∀ᶠ x in (l : Filter α), u x ∈ D.W ∧ Integral (u x))
    (hn : ∀ᶠ x in (l : Filter α), D.J j (D.N (u x)) = 0)
    (hbd : ∃ C : ℝ, ∀ᶠ x in (l : Filter α), ‖D.J j (u x)‖ ≤ C)
    (hp : Tendsto (fun x => D.P j (D.flow m (z x) (u x))) (l : Filter α) (𝓝 0)) :
    ∃ a ∈ D.W, Integral a ∧ D.J j (D.N a) = 0 ∧ D.P j a = 0 ∧
      ∀ᶠ x in (l : Filter α), D.J j (u x) = D.J j a := by
  obtain ⟨C,hC⟩ := hbd
  let S := {v : Space I | Integral v ∧ ‖v‖ ≤ C}
  letI : Finite S := (MetricCompact.finite_integral_norm_le C).to_subtype
  have h : ∀ᶠ x in (l : Filter α), ∃ v : S, D.J j (u x) = v.val :=
    (hu.and hC).mono fun x hx => ⟨⟨_,D.integral j hj _ hx.1.2,hx.2⟩,rfl⟩
  obtain ⟨v,hv⟩ := Ultrafilter.eventually_exists_iff.mp h
  obtain ⟨x,⟨hx,hi⟩,hn',he⟩ := (hu.and (hn.and hv)).exists
  have hh := hv.mono fun _ h => h.trans he.symm
  refine ⟨u x,hx,hi,hn',?_,hh⟩
  exact tendsto_nhds_unique tendsto_const_nhds (hp.congr' ((hn.and hh).mono fun y hy =>
    (D.zero_order hj hy.1 _ _).trans (D.test_eq hj hy.2)))

theorem stabilizes_relative (hz : Tendsto (fun x => (z x).im) (l : Filter α) atTop)
    (hu : ∀ᶠ x in (l : Filter α), u x ∈ D.W ∧ Integral (u x))
    (hbd : ∃ C : ℝ, ∀ᶠ x in (l : Filter α), ‖D.J 0 (u x)‖ ≤ C)
    (hp : ∀ j ≤ D.d, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in (l : Filter α),
      ‖D.P j (D.flow m (z x) (u x))‖ ≤ ε * (1 + ‖D.J j (D.flow m (z x) (u x))‖)) :
    ∃ a ∈ D.W, Integral a ∧ D.N a = 0 ∧ D.P D.d a = 0 ∧ ∀ᶠ x in (l : Filter α), u x = a := by
  have h (j : ℕ) (hj : j ≤ D.d) :
      ∃ a ∈ D.W, Integral a ∧ D.J j (D.N a) = 0 ∧ D.P j a = 0 ∧
        ∀ᶠ x in (l : Filter α), D.J j (u x) = D.J j a := by
    induction j with
    | zero =>
      have hn := hu.mono fun _ h => D.first _ h.1
      apply D.constant_layer (m := m) (z := z) hj hu hn hbd
      obtain ⟨C,hC⟩ := hbd
      apply absorb (hp 0 hj) |C| (abs_nonneg _)
      filter_upwards [hn,hC] with x hn hC
      rw [show D.J 0 (D.flow m (z x) (u x)) = D.J 0 (u x) from D.coordinates.zero_order hj hn m _]
      exact (hC.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)))
    | succ j ih =>
      have hj' : j < D.d := hj
      obtain ⟨a,ha,hi,hn,hP,he⟩ := ih hj'.le
      obtain ⟨C,hC,hbound⟩ := D.norm_next_le hj' ha hi.real hP hn
      have ht : Tendsto (fun x => D.P (j+1) (D.flow m (z x) (u x))) (l : Filter α) (𝓝 0) := by
        apply absorb (hp (j+1) hj) C hC
        filter_upwards [he,hu] with x hx hu
        rw [D.next_order hj' hx hn m,show D.J (j+1) (D.flow m (z x) (u x)) = D.J (j+1) (u x + z x • D.N a)
          from D.coordinates.next_order hj' hx hn m (z x)]
        exact hbound _ hu.2.real hx _
      obtain ⟨hn',b,hb⟩ := D.step hj' ha hi.real hP hn hz ((hu.mono fun _ h => h.2.real).and he)
        (ht.congr' (he.mono fun x h => D.next_order hj' h hn m (z x)))
      apply D.constant_layer hj hu (he.mono fun _ h => (D.lower_eq hj' h).trans hn') _ ht
      exact ⟨‖b‖+1,(hb.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))).mono fun _ h => h.le⟩
  obtain ⟨a,ha,hi,hn,hp,he⟩ := h D.d le_rfl
  exact ⟨a,ha,hi,D.last (hn.trans (map_zero _).symm),hp,he.mono fun _ hx => D.last hx⟩

end ZilberPink.Coordinates.WeightDescent.Model
