import ZilberPink.FineMap
import ZilberPink.AAVNewton

/-!
# An analytic section on a full polydisk

All equations of the completed system on the selected
rows hold throughout the section. The inverse property
is valid on a larger open ball in the total space.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

structure FineSheet (a : ℕ) (j : Fin (dimension N.s) ↪ Fin n) (R : ℝ) where
  pos : 0 < R
  lift : Vec (dimension N.s) → Vec n
  center : lift (x a ∘ j) = x a
  analytic : AnalyticOnNhd ℂ lift (ball (x a ∘ j) R)
  projects : ∀ t ∈ ball (x a ∘ j) R, lift t ∘ j = t
  equations : ∀ t ∈ ball (x a ∘ j) R, ∀ i ∈ N.s, eval (lift t) (N.p a i) = 0
  lipschitz : ∀ t ∈ ball (x a ∘ j) R, ∀ w ∈ ball (x a ∘ j) R,
    dist (lift t) (lift w) ≤ 2 * dimension N.s * dist t w
  recovers : ∀ w ∈ ball (x a) (32*((1+dimension N.s)*R)),
    (∀ i ∈ N.s, eval w (N.p a i) = 0) → lift (w ∘ j) = w

variable {N} {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}

theorem TangentLift.exists_fineSheet (T : N.TangentLift a j) (hr : 0 < R)
    (hz : ∀ i ∈ N.s, eval (x a) (N.p a i) = 0)
    (hb : ∀ w ∈ ball (x a) (32*((1+dimension N.s)*R)),
      (1+dimension N.s)*‖fderiv ℂ (N.delta a) w - ContinuousLinearMap.id ℂ (Vec n)‖ ≤ 1/2) :
    Nonempty (N.FineSheet a j R) := by
  let d := dimension N.s
  let r := (1 + (d:ℝ)) * R
  obtain ⟨f,h₀,hf,he,hi,hb⟩ := exists_analytic_inverse_on_ball (R := r) (by positivity) T.map_analytic
    (fun w hw => (T.map_bound w).trans (hb w hw))
  rw [T.map_center] at h₀ hf he hb
  let b := x a ∘ j
  let p := fun t => T.D (t-b)
  have hp (t) : AnalyticAt ℂ p t := (T.D.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hd (v) : ‖T.D v‖ ≤ (d:ℝ) * ‖v‖ :=
    (T.D.le_opNorm v).trans (mul_le_mul_of_nonneg_right T.bound (norm_nonneg _))
  have ht (t) (h : t ∈ ball b R) : p t ∈ ball 0 (8*r) := by
    apply mem_ball_zero_iff.mpr
    rw [mem_ball,dist_eq_norm] at h
    apply lt_of_le_of_lt ((hd _).trans (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)))
    dsimp only [r]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨⟨hr,f ∘ p,?_,fun t h => (hf _ (ht t h)).comp (hp t),?_,?_,?_,?_⟩⟩
  · change f (T.D (b-b)) = _
    rw [sub_self,map_zero,h₀]
  · intro t h
    have h' := congrArg (selectMap j) (he _ (ht t h)).1
    rw [T.map_projects,map_sub,show p t = _ from rfl,T.projection] at h'
    exact sub_left_inj.mp h'
  · intro t h
    apply (N.delta_iff hz _).mp
    apply (T.map_tangent _).mp
    change T.map (f (p t)) ∈ _
    rw [(he _ (ht t h)).1]
    exact T.tangent _
  · intro t h w hw
    refine (hb _ (ht t h) _ (ht w hw)).trans ?_
    rw [mul_assoc,dist_eq_norm,dist_eq_norm]
    change 2 * ‖T.D (t-b) - T.D (w-b)‖ ≤ _
    rw [← map_sub,sub_sub_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (hd _) zero_le_two
  intro w hw he
  have hm := (T.map_tangent w).mpr ((N.delta_iff hz _).mpr he)
  change f (T.D (selectMap j w - selectMap j (x a))) = w
  rw [← map_sub,← T.map_projects,T.inverse _ hm,hi w hw]

end MaximalSystem
end
end ZilberPink.Precision.Locus
