import ZilberPink.WeilBandAlgebra

/-! # Commuting with the Hodge grading preserves the estimates -/

namespace ZilberPink.Coordinates.WeilBand

open Filter Matrix SplitLimit
open scoped Topology

noncomputable section

variable {r : ℕ} {g : Scale r} {N Y G : Mat r} {A : Family r}

theorem limit_ad {X : Mat r} (hx : Limit (recover g (fun _ => X))) (h : Limit (recover g A)) :
    Limit (recover g (ad X A)) := by
  let f : Family r := fun _ => X
  change Limit (recover g (f*A-A*f))
  rw [recover_sub,recover_mul,recover_mul]
  exact (hx.mul h).sub (h.mul hx)

theorem Band.weight (ha : Band g N A) (hy : Limit (recover g (fun _ => Y)))
    (he : SplitLimit.comm N Y = (2:ℂ) • N) : Band g N (ad Y A) := by
  intro k
  induction k generalizing A with
  | zero => exact limit_ad hy ha.limit
  | succ k ih =>
    refine ⟨limit_ad hy ha.limit,?_⟩
    rw [ad_comm,he,ad_const_smul]
    exact (ih ha.deriv).add (ha.deriv.smul _ k)

structure Graded (g : Scale r) (N G : Mat r) : Prop where
  closed : ∀ {A}, Band g N A → Band g N (ad G A)

theorem graded_of_comm (hy : Limit (recover g (fun _ => Y))) (he : SplitLimit.comm N Y = (2:ℂ) • N)
    (hu : Limit (recover g (fun _ => G-Complex.I • N))) (hg : SplitLimit.comm N G = Complex.I • Y) : Graded g N G := by
  have hl {A : Family r} (ha : Band g N A) : Limit (recover g (ad G A)) := by
    rw [show G = (G-Complex.I • N)+Complex.I • N by simp,ad_const_add,ad_const_smul,recover_add]
    exact (limit_ad hu ha.limit).add (ha.deriv.smul _).limit
  constructor
  intro A ha k
  induction k generalizing A with
  | zero => exact hl ha
  | succ k ih =>
    refine ⟨hl ha,?_⟩
    rw [ad_comm,hg,ad_const_smul]
    exact (ih ha.deriv).add ((ha.weight hy he).smul _ k)

end
end ZilberPink.Coordinates.WeilBand
