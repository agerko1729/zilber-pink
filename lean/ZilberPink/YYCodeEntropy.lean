import ZilberPink.YYUniform

/-!
# Bounding conditional entropy by the size of an auxiliary alphabet
-/

namespace ZilberPink.Entropy
noncomputable section

variable {Ω E Y C : Type*} [Fintype Ω]

theorem mass_pos (f : Ω → Y) (x : Ω) : 0 < mass f (f x) := by
  haveI : Nonempty {y // f y = f x} := ⟨⟨x,rfl⟩⟩
  exact Nat.cast_pos.mpr Nat.card_pos

theorem mass_mono (f : Ω → Y) (g : Ω → C) (h : ∀ x y, f x = f y → g x = g y) (x : Ω) :
    mass f (f x) ≤ mass g (g x) := by
  apply Nat.cast_le.mpr
  let L : {y // f y = f x} → {y // g y = g x} := fun y => ⟨y.val, h _ _ y.property⟩
  exact Nat.card_le_card_of_injective L (fun _ _ he =>
    Subtype.ext (congrArg (fun a : {y // g y = g x} => a.val) he))

theorem sum_mass [Fintype E] (e : Ω → E) (f : E → ℝ) :
    (∑ a, mass e a * f a) = ∑ x, f (e x) := by
  classical
  simp_rw [mass_eq_sum, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

variable [Fintype E] [Fintype C]

private theorem sum_inverse_atom (e : Ω → E) (c : Ω → C) :
    (∑ x, mass e (e x) / mass (fun y => (e y,c y)) (e x,c x)) ≤
      (Fintype.card Ω : ℝ) * Fintype.card C := by
  classical
  let p := fun x => (e x,c x)
  let f := fun a : E × C => mass e a.1 / mass p a
  change (∑ x, f (p x)) ≤ _
  rw [← sum_mass p f]
  calc
    _ ≤ ∑ a : E × C, mass e a.1 := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : mass p a = 0
      · rw [ha, zero_mul]
        exact Nat.cast_nonneg _
      · exact le_of_eq (mul_div_cancel₀ _ ha)
    _ = _ := by
      have he := sum_mass e (fun _ => 1)
      simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, he, mul_comm]

/-- Given `e`, the output `f` is determined by a code in a finite
alphabet. The codes need not be balanced. -/
theorem uniformConditional_le_log_card [Nonempty Ω] [Nonempty C]
    (e : Ω → E) (f : Ω → Y) (c : Ω → C)
    (h : ∀ x y, e x = e y → c x = c y → f x = f y) :
    uniformConditional e f ≤ Real.log (Fintype.card C) := by
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let K : ℝ := Fintype.card C
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  let p := fun x => (e x, f x)
  let q := fun x => (e x, c x)
  have hle (x : Ω) : mass q (q x) ≤ mass p (p x) := by
    apply mass_mono
    intro a b he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext h₁ (h a b h₁ h₂)
  have hi (x : Ω) : -Real.log (mass p (p x) / mass e (e x)) ≤
      Real.log K + (mass e (e x) / mass q (q x)) * K⁻¹ - 1 := by
    have hq := mass_pos q x
    have he := mass_pos e x
    have h₁ := Real.log_le_log (div_pos hq he) (div_le_div_of_nonneg_right (hle x) he.le)
    have h₂ := Real.log_le_sub_one_of_pos (div_pos (div_pos he hq) hK)
    rw [Real.log_div (div_ne_zero he.ne' hq.ne') hK.ne',
      Real.log_div he.ne' hq.ne', div_eq_mul_inv] at h₂
    rw [Real.log_div hq.ne' he.ne'] at h₁
    linarith only [h₁,h₂]
  change (∑ x, -Real.log (mass p (p x) / mass e (e x))) / Fintype.card Ω ≤ Real.log K
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ x, (Real.log K + (mass e (e x) / mass q (q x)) * K⁻¹ - 1) :=
      Finset.sum_le_sum (fun x _ => hi x)
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hb : (∑ x, mass e (e x) / mass q (q x)) * K⁻¹ ≤ Fintype.card Ω :=
        (div_le_iff₀ hK).mpr (sum_inverse_atom e c)
      linarith only [hb]

end
end ZilberPink.Entropy
