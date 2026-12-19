import ZilberPink.FineSample
import ZilberPink.FineUniform

/-!
# A single-sheet return at cost \(k^{1+o(1)}\)

The bound includes the field degree. The strict
saving below exponent one at this same resolution
does not follow from dyadic rounding.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

variable {j : Fin (dimension N.s) ↪ Fin n} {κ : ℝ}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hF : ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (fineRadius u κ a)))

include hu hm hj hκ hF

theorem exists_dyadic_return :
    ∃ (y : ℕ → Vec n) (d h : ℕ → ℕ), N.FineReturn κ j y ∧ Subpower L d u ∧
      (∀ᶠ a in (L : Filter ℕ), ArithmeticCost (y a) (d a) (h a)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a in (L : Filter ℕ), (d a:ℝ) * (1+h a) ≤ (fineScale u κ a)^(1+ε) := by
  classical
  obtain ⟨b,hb,hb'⟩ := N.exists_relativeLift hu hm hj hκ
  let k := fineScale u κ
  let m := fun a => fineBits (k a)
  let d := fun a => Module.finrank ℚ Gaussian.field * b a
  let h := fun a => b a * (3*m a+2)
  let S := fun a y => N.OverFine κ j a y ∧ ArithmeticCost y (d a) (h a)
  let y := fun a => if ht : ∃ y, S a y then ht.choose else x a
  have hk := tendsto_fineScale hu.2 (hu.1.trans_lt hκ)
  have hd : Subpower L d u := (subpower_const hu.2 _).mul hb
  have ht : ∀ᶠ a in (L : Filter ℕ), S a (y a) := by
    filter_upwards [hF,hb',hk.eventually fineBits_accuracy,eventually_all.mpr (fun i => hm i κ hκ)] with a hF hb ha hm
    obtain ⟨F⟩ := hF
    have he : ∃ y, S a y := by
      obtain ⟨t,ht,h⟩ := F.exists_dyadic_sample (m := m a) ha.1
        (fun i => (add_le_add_left (hm (j i)) 1).trans ha.2) hb
      exact ⟨F.lift t,⟨F,t,ht,rfl⟩,h⟩
    simpa only [y,dif_pos he] using he.choose_spec
  refine ⟨y,d,h,ht.mono fun _ h => h.1,hd,ht.mono fun _ h => h.2,fun ε hε => ?_⟩
  have he : Subpower L (fun a => d a * (1 + b a)) u := hd.mul ((subpower_const hu.2 1).add hu.2 hb)
  filter_upwards [hk.eventually (eventually_gt_atTop 0),hk.eventually (fineBits_cost (half_pos hε)),
    subpower_fineScale hu.2 (hu.1.trans_lt hκ) he (half_pos hε)] with a ha hm' he
  push_cast at he
  calc
    _ ≤ (d a:ℝ) * (1+b a) * (3*(m a:ℝ)+2) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold h
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (m a)]
    _ ≤ (k a)^(ε/2) * (k a)^(1+ε/2) := mul_le_mul he hm' (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add ha,show ε/2+(1+ε/2) = 1+ε by ring]

theorem exists_coarse_return {κ' : ℝ} (hk : κ < κ') :
    ∃ (y : ℕ → Vec n) (d h : ℕ → ℕ) (ε : ℝ), N.FineReturn κ j y ∧ Subpower L d u ∧ 0 < ε ∧
      ∀ᶠ a in (L : Filter ℕ), ArithmeticCost (y a) (d a) (h a) ∧
        (d a:ℝ) * (1+h a) ≤ (fineScale u κ' a)^(1-ε) := by
  obtain ⟨y,d,h,hy,hd,ha,hb⟩ := N.exists_dyadic_return hu hm hj hκ hF
  have hp := hu.1.trans_lt hκ
  let ε := (κ'-κ)/(κ'+κ)
  have hε : 0 < ε := div_pos (sub_pos.mpr hk) (add_pos (hp.trans hk) hp)
  have he : κ * (1+ε) = κ' * (1-ε) := by
    have hne := (add_pos (hp.trans hk) hp).ne'
    dsimp only [ε]
    field_simp
    ring
  refine ⟨y,d,h,ε,hy,hd,hε,?_⟩
  filter_upwards [ha,hb ε hε] with a ha h
  refine ⟨ha,?_⟩
  unfold fineScale at h ⊢
  rw [← Real.rpow_mul (Nat.cast_nonneg _),he,Real.rpow_mul (Nat.cast_nonneg _)] at h
  exact h

end MaximalSystem
end
end ZilberPink.Precision.Locus
