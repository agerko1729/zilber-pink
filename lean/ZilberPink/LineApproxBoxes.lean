import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pigeonhole principle in a complex square

The radius and inverse mesh are positive integers.
-/

namespace ZilberPink.Precision.LineApprox

noncomputable section

variable (R S : ℕ)

private def bucket (x : ℝ) := ⌊(x+R)*S⌋₊

private theorem bucket_lt {x : ℝ} (hx : |x| ≤ R) : bucket R S x < 2*R*S+1 := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp hx
  have h : (x+R)*S ≤ ((2*R*S:ℕ):ℝ) := by
    push_cast
    gcongr
    linarith
  exact Nat.lt_succ_of_le (Nat.floor_le_of_le h)

private theorem bucket_dist {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (h : bucket R S x = bucket R S y) :
    |x-y| * S < 1 := by
  have he (x : ℝ) (hx : |x| ≤ R) : (bucket R S x:ℝ) ≤ (x+R)*S ∧ (x+R)*S < (bucket R S x:ℝ)+1 :=
    ⟨Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp hx).1]) (Nat.cast_nonneg _)),Nat.lt_floor_add_one _⟩
  obtain ⟨h₁,h₂⟩ := he x hx
  obtain ⟨h₃,h₄⟩ := he y hy
  rw [h] at h₁ h₂
  rcases le_total y x with hu|hu
  · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith

theorem exists_close {α : Type*} [Fintype α] (f : α → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ R) (hc : (2*R*S+1)^2 < Fintype.card α) :
    ∃ i j, i ≠ j ∧ ‖f i - f j‖ * S < 2 := by
  have hr i := (Complex.abs_re_le_norm (f i)).trans (hf i)
  have hi i := (Complex.abs_im_le_norm (f i)).trans (hf i)
  let b (i : α) : Fin (2*R*S+1) × Fin (2*R*S+1) :=
    (⟨bucket R S (f i).re,bucket_lt _ _ (hr i)⟩,⟨bucket R S (f i).im,bucket_lt _ _ (hi i)⟩)
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simpa [pow_two] using hc)
  have h₁ := bucket_dist R S (hr i) (hr j) (congrArg (fun a => a.1.val) he)
  have h₂ := bucket_dist R S (hi i) (hi j) (congrArg (fun a => a.2.val) he)
  have hh := mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im (f i-f j)) (Nat.cast_nonneg (α:=ℝ) S)
  rw [Complex.sub_re,Complex.sub_im] at hh
  exact ⟨i,j,hn,by linarith⟩

end
end ZilberPink.Precision.LineApprox
