import ZilberPink.PointMotionTrace

/-!
# Multiplicative costs for chains of holomorphic disks

On a half interval with a step size growing linearly from
one endpoint, the total cost grows at most polynomially
in the interval length. A bounded number of exceptional
radii preserves this estimate.
-/

namespace ZilberPink.Coordinates.PunctureChain

open Filter Set Metric
open scoped Topology
noncomputable section

/-- A symmetric multiplicative bound for motion between points. -/
structure Cost (β : Type*) where
  move : β → β → ℝ → Prop
  mono : ∀ {x y K L}, move x y K → K ≤ L → move x y L
  symm : ∀ {x y K}, move x y K → move y x K
  trans : ∀ {x y z K L}, move x y K → move y z L → move x z (K * L)

namespace Cost

variable {β : Type*} (D : Cost β) {f : ℝ → β} {t e : ℝ} {N : ℕ}

theorem half_interval (ht : 0 ≤ t) (he : 0 < e) (hN : (2:ℝ) ≤ (1+e)^N)
    (hs : ∀ x y, 0 ≤ x → x ≤ y → y ≤ t → y-x ≤ e*(1+x) → D.move (f x) (f y) 2) :
    D.move (f 0) (f t) (2*(1+t)^N) := by
  have h (k : ℕ) : ∀ y : ℝ, 0 ≤ y → y ≤ t → y ≤ k*e → D.move (f 0) (f y) (2*(1+y)^N) := by
    induction k with
    | zero =>
      intro y hy _ hk
      have heq : y = 0 := le_antisymm (by simpa using hk) hy
      subst y
      simpa using hs 0 0 le_rfl le_rfl ht (by linarith)
    | succ k ih =>
      intro y hy hyt hk
      by_cases hh : y ≤ e
      · apply D.mono (hs 0 y le_rfl hy hyt (by linarith))
        exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith))
      let x := (y-e)/(1+e)
      have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) (by linarith)
      have hz : x * (1+e) = y-e := div_mul_cancel₀ _ (by linarith)
      have hxy : x ≤ y := by nlinarith only [hz,he,mul_nonneg hx he.le]
      have hke : x ≤ k*e := by
        rw [Nat.cast_succ] at hk
        nlinarith only [hk,hz,mul_nonneg hx he.le]
      have hm := D.trans (ih x hx (hxy.trans hyt) hke) (hs x y hx hxy hyt (by nlinarith only [hz]))
      apply D.mono hm
      rw [show 1+y = (1+x)*(1+e) by nlinarith only [hz],mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left hN (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (t/e)
  exact h k t ht le_rfl ((div_lt_iff₀ he).mp hk).le

theorem interval (he : 0 < e) (hN : (2:ℝ) ≤ (1+e)^N) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |y-x| ≤ e * (1 + min (x-a) (b-x)) → D.move (f x) (f y) 2) :
    D.move (f a) (f b) ((2*(1+(b-a))^N)^2) := by
  let t := (b-a)/2
  have ht : 0 ≤ t := by unfold t; linarith
  have hb : 2*t = b-a := by unfold t; ring
  have h₁ := D.half_interval (f := fun s => f (a+s)) ht he hN (by
    intro x y hx hxy hy hh
    apply hs (a+x) ⟨by linarith,by linarith⟩ (a+y) ⟨by linarith,by linarith⟩
    rw [min_eq_left (by linarith),abs_of_nonneg (by linarith)]
    nlinarith only [hh])
  have h₂ := D.half_interval (f := fun s => f (b-s)) ht he hN (by
    intro x y hx hxy hy hh
    apply hs (b-x) ⟨by linarith,by linarith⟩ (b-y) ⟨by linarith,by linarith⟩
    rw [min_eq_right (by linarith),abs_of_nonpos (by linarith)]
    nlinarith only [hh])
  simp only [add_zero] at h₁
  simp only [sub_zero,show b-t=a+t by linarith] at h₂
  apply D.mono (D.trans h₁ (D.symm h₂))
  rw [← pow_two]
  gcongr
  linarith

theorem across (F : Finset ℝ) {a b K : ℝ} (hab : a ≤ b) (hK : 1 ≤ K)
    (hs : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ t ∈ F, t ∉ Ioo x y) → D.move (f x) (f y) K) :
    D.move (f a) (f b) (K^(2^F.card)) := by
  classical
  induction F using Finset.induction_on generalizing a b with
  | empty => simpa using hs a b le_rfl hab le_rfl (by simp)
  | @insert t F ht ih =>
    have hm (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) (ht' : t ∉ Ioo x y) :
        D.move (f x) (f y) (K^(2^F.card)) := by
      refine ih hxy (fun u v hu huv hv hf => hs u v (hx.trans hu) huv (hv.trans hy) ?_)
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | h
      · exact fun h => ht' ⟨hu.trans_lt h.1,h.2.trans_le hv⟩
      · exact hf _ h
    rw [Finset.card_insert_of_notMem ht,pow_succ,pow_mul,pow_two]
    by_cases h : t ∈ Ioo a b
    · exact D.trans (hm a t le_rfl h.1.le h.2.le (by simp)) (hm t b h.1.le h.2.le le_rfl (by simp))
    exact D.mono (hm a b le_rfl hab le_rfl h) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK))

end Cost

end
end ZilberPink.Coordinates.PunctureChain
