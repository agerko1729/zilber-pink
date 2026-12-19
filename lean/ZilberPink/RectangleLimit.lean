import ZilberPink.RectangleAnchored
import ZilberPink.RectangleMidpoint

/-!
# Limiting equality of the two sides in the ADC swap lemma
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {I : Type*} {l : Filter I} {S : I → Law}

theorem second_vanish (ht : SmallTails l S) (hg : Tendsto (fun i => (S i).firstAbove 0) l (𝓝 0)) :
    Tendsto (fun i => (S i).second) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := ht (ε/2) (by positivity)
  have hs : ∀ᶠ i in l, 2*(L:ℝ)*(S i).firstAbove 0 < ε/2 :=
    (hg.const_mul (2*(L:ℝ))).eventually (gt_mem_nhds (by simpa using (show 0 < ε/2 by positivity)))
  filter_upwards [hL,hs] with i hi hi'
  have h := ((S i).secondAbove_step (s := 0) (t := L) le_rfl (by positivity)).1
  rw [secondAbove_zero,sub_zero] at h
  have hz := (S i).secondAbove_nonneg 0
  rw [secondAbove_zero] at hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hz]
  linarith only [hi,hi',h,(S i).secondAbove_le_tail (s := L) (by positivity)]

variable {P Q P' Q' R : I → Law} {x y x' y' : ℝ} [l.NeBot]

/-- Distances of the four sides converge. No uniform tail assumption
    on any of these four laws is used. -/
theorem anchored_eq (ht : SmallTails l R) (hg : Tendsto (fun i => (S i).firstAbove 0) l (𝓝 0))
    (htri : ∀ᶠ i in l, Through (P i) (P' i) (S i) ∧ Through (Q i) (Q' i) (S i) ∧
      Through (P i) (Q i) (R i) ∧ Through (P' i) (Q' i) (R i))
    (hp : Tendsto (fun i => (P i).second) l (𝓝 x))
    (hq : Tendsto (fun i => (Q i).second) l (𝓝 y))
    (hp' : Tendsto (fun i => (P' i).second) l (𝓝 x'))
    (hq' : Tendsto (fun i => (Q' i).second) l (𝓝 y')) :
    x-y = x'-y' := by
  let C := |x| + |x'| + |y| + |y'| + 1
  have hc : x < C ∧ x' < C ∧ y < C ∧ y' < C := by
    refine ⟨?_,?_,?_,?_⟩ <;> unfold C <;>
      linarith only [le_abs_self x,le_abs_self x',le_abs_self y,le_abs_self y',
        abs_nonneg x,abs_nonneg x',abs_nonneg y,abs_nonneg y']
  have h := anchored_limit ht hg htri (C := C) (by
    filter_upwards [hp.eventually (gt_mem_nhds hc.1), hp'.eventually (gt_mem_nhds hc.2.1),
      hq.eventually (gt_mem_nhds hc.2.2.1), hq'.eventually (gt_mem_nhds hc.2.2.2)] with i hi hi' hj hj'
    exact ⟨hi.le,hi'.le,hj.le,hj'.le⟩)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hp.sub hq).sub (hp'.sub hq')) h)

end
end ZilberPink.Transport.Law
