import ZilberPink.WeilBandAlgebra

/-! # Complex conjugation in a real grading -/

namespace ZilberPink.Coordinates.WeilBand

open Filter Matrix SplitLimit
open scoped Topology

noncomputable section

variable {r : ℕ}

def bar : Mat r →+* Mat r := (starRingEnd ℂ).mapMatrix

theorem bar_left (e : RationalChange r) : bar e.l = e.l := by
  ext i j
  obtain ⟨q,hq⟩ := e.l_rat i j
  change star (e.l i j) = e.l i j
  simp [← hq]

theorem bar_right (e : RationalChange r) : bar e.v = e.v := bar_left e⁻¹

theorem bar_bar (A : Mat r) : bar (bar A) = A := by ext i j;exact star_star _

theorem bar_action (A : Mat r) (v : Vec r) : (bar A).mulVec (star v) = star (A.mulVec v) := by
  funext i
  change (∑ j, star (A i j)*star (v j)) = star (∑ j, A i j*v j)
  simp only [star_sum,star_mul']

theorem continuous_bar : Continuous (bar : Mat r → Mat r) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_star.comp ((continuous_apply j).comp (continuous_apply i))

variable {g : Scale r} {N : Mat r} {A : Family r}

theorem Band.bar (h : Band g N A) (hr : WeilBand.bar N = N) : Band g N (fun n => WeilBand.bar (A n)) := by
  have hd (M : Family r) : ad N (fun n => WeilBand.bar (M n)) = fun n => WeilBand.bar (ad N M n) := by
    funext n
    simp only [ad,SplitLimit.comm,map_sub,map_mul,hr]
  have hl {M : Family r} (h : Band g N M) : Limit (recover g (fun n => WeilBand.bar (M n))) := by
    obtain ⟨X,hX⟩ := h.limit
    refine ⟨_,((continuous_bar.tendsto _).comp hX).congr' (Eventually.of_forall fun n => ?_)⟩
    simp only [Function.comp_apply,recover,map_mul,bar_left,bar_right]
  intro k
  induction k generalizing A with
  | zero => exact hl h
  | succ k ih => exact ⟨hl h,by rw [hd];exact ih h.deriv⟩

end
end ZilberPink.Coordinates.WeilBand
