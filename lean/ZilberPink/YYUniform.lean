import ZilberPink.Entropy
import Mathlib.Data.Fintype.BigOperators

/-!
# Conditional entropy of uniform finite samples

Changing coordinates by a bijection to background data and an unread
string gives exactly the mixture in `Entropy.lean`, with uniform weights.
-/

namespace ZilberPink.Entropy
noncomputable section

variable {Ω B E Y : Type*} [Fintype Ω]

/-- Counting measure of a fiber. -/
def mass (e : Ω → E) (a : E) : ℝ := Nat.card {x // e x = a}

theorem mass_eq_sum (e : Ω → E) (a : E) [DecidableEq E] :
    mass e a = ∑ x, if e x = a then (1 : ℝ) else 0 := by
  classical
  simp [mass, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Entropy of the output `f` conditioned on `e`, in natural units,
under uniform sampling of the entire finite sample space. -/
def uniformConditional (e : Ω → E) (f : Ω → Y) : ℝ :=
  (∑ x, -Real.log (mass (fun y => (e y, f y)) (e x, f x) / mass e (e x))) /
    Fintype.card Ω

variable [Fintype B] {N : ℕ}

theorem mass_split (L : B × Fin N ≃ Ω) (e : Ω → E) (e₀ : B → E)
    (he : ∀ b j, e (L (b,j)) = e₀ b) (a : E) :
    mass e a = (backgrounds e₀ a).card * (N : ℝ) := by
  classical
  rw [mass_eq_sum, ← L.sum_comp, Fintype.sum_prod_type]
  simp_rw [he]
  simp [backgrounds, ← Finset.sum_filter]

theorem mass_joint_split (L : B × Fin N ≃ Ω) (e : Ω → E) (e₀ : B → E)
    (he : ∀ b j, e (L (b,j)) = e₀ b) (f : Ω → Y) (a : E) (y : Y) :
    mass (fun x => (e x, f x)) (a,y) =
      ∑ b ∈ backgrounds e₀ a, (fiber (fun j => f (L (b,j))) y : ℝ) := by
  classical
  rw [mass_eq_sum, ← L.sum_comp, Fintype.sum_prod_type, backgrounds, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : e₀ b = a
  · simp only [he, hb, Prod.mk.injEq, true_and, if_true]
    exact (mass_eq_sum (fun j => f (L (b,j))) y).symm
  · simp [he, hb]

theorem uniformConditional_split [Nonempty B] (L : B × Fin N ≃ Ω)
    (e : Ω → E) (e₀ : B → E) (he : ∀ b j, e (L (b,j)) = e₀ b) (f : Ω → Y) :
    uniformConditional e f = conditionalEntropy (fun _ => (Fintype.card B : ℝ)⁻¹) e₀
      (fun b j => f (L (b,j))) := by
  classical
  have hpos : 0 < (Fintype.card B : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have h (a : E) (y : Y) :
      atom (fun _ => (Fintype.card B : ℝ)⁻¹) e₀ (fun b j => f (L (b,j))) a y =
        mass (fun x => (e x, f x)) (a,y) / mass e a := by
    rw [mass_joint_split L e e₀ he, mass_split L e e₀ he, atom, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_comm _ (Fintype.card B : ℝ)⁻¹, mul_assoc,
      mul_div_mul_left _ _ hpos.ne']
  rw [uniformConditional, ← L.sum_comp, Fintype.sum_prod_type, ← Fintype.card_congr L,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  simp only [conditionalEntropy, he, h, ← Finset.mul_sum]
  rw [div_mul_eq_div_div_swap, inv_mul_eq_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

end
end ZilberPink.Entropy
