import ZilberPink.CircleLine
import ZilberPink.DetectorAction
import ZilberPink.TensorCut

/-!
# Circle weights of the tensor representation on ordered minors

In the Hodge basis each nontrivial tensor factor has circle weight
`2 * a j - w`. Column indices and padding contribute zero. A fixed
vector is characterized by the vanishing of all coordinates with
nonzero total weight.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r m k : ℕ}

/-- Total circle weight of the row indices. -/
def weight (w : ℤ) (a : Fin r → ℤ) (s : Word r m k) : ℤ :=
  ∑ i, label w a (s i).1

/-- The first Hodge index of a word is the sum over the unpadded entries. -/
def firstIndex (a : Fin r → ℤ) (s : Word r m k) : ℤ :=
  ∑ i, ∑ j, ((s i).1 j).elim 0 a

/-- Number of unpadded row entries in a word. -/
def degree (s : Word r m k) : ℕ :=
  ∑ i, ∑ j, ((s i).1 j).elim 0 (fun _ => 1)

theorem weight_eq (w : ℤ) (a : Fin r → ℤ) (s : Word r m k) :
    weight w a s = 2 * firstIndex a s - (degree s : ℤ) * w := by
  simp only [weight, label, firstIndex, degree, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  cases (s i).1 j <;> simp

/-- Changes of frame preserve the degree, so each fixed degree can
be treated separately. -/
theorem degree_eq_of_rho_ne_zero {B : Mat r} {s t : Word r m k}
    (h : rho m k B s t ≠ 0) : degree s = degree t := by
  apply Finset.sum_congr rfl
  intro i _
  have hb : Stack.block (act m B) (s i) (t i) ≠ 0 :=
    fun he => h (Finset.prod_eq_zero (Finset.mem_univ i) he)
  have hA : act m B (s i).1 (t i).1 ≠ 0 := fun he => hb (by simp [Stack.block, he])
  apply Finset.sum_congr rfl
  intro j _
  have hp : pad B ((s i).1 j) ((t i).1 j) ≠ 0 :=
    fun he => hA (Finset.prod_eq_zero (Finset.mem_univ j) he)
  cases hs : (s i).1 j <;> cases ht : (t i).1 j <;> simp [pad, hs, ht] at hp ⊢

private theorem block_diagonal {I : Type} [DecidableEq I] (u : I → ℂ) :
    Stack.block (Matrix.diagonal u) = Matrix.diagonal (fun i : I × I => u i.1) := by
  ext ⟨i, j⟩ ⟨l, n⟩
  by_cases h : j = n <;> simp [Stack.block, Matrix.diagonal_apply, h]

private theorem power_diagonal {I : Type} [DecidableEq I] (k : ℕ) (u : I → ℂ) :
    Plucker.power k (Matrix.diagonal u) = Matrix.diagonal (fun s : Fin k → I => ∏ i, u (s i)) := by
  ext s t
  simp only [Plucker.power, Matrix.diagonal_apply]
  by_cases h : s = t
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Homotheties act on a word by its unpadded degree. -/
theorem rho_scalar (m k : ℕ) (z : ℂ) :
    rho m k (z • (1 : Mat r)) =
      Matrix.diagonal (fun s : Word r m k => z ^ degree s) := by
  have he : z • (1 : Mat r) = Matrix.diagonal (fun _ => z) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [rho, he, act_diagonal, block_diagonal, power_diagonal]
  congr 1
  funext s
  have hp (q : Option (Fin r)) : q.elim 1 (fun _ => z) = z ^ q.elim 0 (fun _ => 1 : Fin r → ℕ) := by
    cases q <;> simp
  simp only [hp, Finset.prod_pow_eq_pow_sum, degree]

private theorem zpow_weight (w : ℤ) (a : Fin r → ℤ) (s : Word r m k)
    {t : ℂ} (ht : t ≠ 0) : (∏ i, t ^ label w a (s i).1) = t ^ weight w a s := by
  suffices h : ∀ S : Finset (Fin k), (∏ i ∈ S, t ^ label w a (s i).1) =
      t ^ (∑ i ∈ S, label w a (s i).1) from h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ht, ih]

/-- On the unit circle the tensor representation is diagonal in the
basis induced by the Hodge frame. -/
theorem rho_torusOperator (m k : ℕ) (w : ℤ) (a : Fin r → ℤ) (B : Mat r)
    {t : ℂ} (ht : t ≠ 0) (hs : star t = t⁻¹) :
    rho m k (torusOperator w a B t) =
      rho m k B * Matrix.diagonal (fun s => t ^ weight w a s) * rho m k B⁻¹ := by
  simp only [rho, act_torusOperator _ _ _ _ ht hs, Stack.block_mul, Plucker.power_mul,
    block_diagonal, power_diagonal, zpow_weight _ _ _ ht]

private theorem circle_character {d : ℤ} (hd : d ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ star t = t⁻¹ ∧ t ^ d ≠ 1 := by
  let t := Complex.exp (Real.pi * Complex.I / d)
  refine ⟨t, Complex.exp_ne_zero _, ?_, ?_⟩
  · simp [t, ← Complex.exp_conj, neg_div, Complex.exp_neg]
  · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    unfold t
    rw [← Complex.exp_int_mul, mul_div_cancel₀ _ hd', Complex.exp_pi_mul_I]
    norm_num

/-- Circle invariance is equivalent to support in weight zero after
changing to the adapted basis. -/
theorem circle_fixed_iff (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0)
    (v : Word r m k → ℂ) :
    (∀ t : ℂ, t ≠ 0 → star t = t⁻¹ → (rho m k (torusOperator w a B t)).mulVec v = v) ↔
      ∀ s, weight w a s ≠ 0 → (rho m k B⁻¹).mulVec v s = 0 := by
  let u := (rho m k B⁻¹).mulVec v
  have hv : (rho m k B).mulVec u = v := by
    unfold u
    rw [Matrix.mulVec_mulVec, ← rho_mul, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),
      rho_one, Matrix.one_mulVec]
  have hi : Function.Injective (rho m k B).mulVec := by
    apply Function.LeftInverse.injective (g := (rho m k B⁻¹).mulVec)
    intro y
    rw [Matrix.mulVec_mulVec, ← rho_mul, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB),
      rho_one, Matrix.one_mulVec]
  have he (t : ℂ) (ht : t ≠ 0) (hs : star t = t⁻¹) :
      (rho m k (torusOperator w a B t)).mulVec v = v ↔ ∀ s, t ^ weight w a s * u s = u s := by
    rw [rho_torusOperator _ _ _ _ _ ht hs, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (rho m k B).mulVec ((Matrix.diagonal _).mulVec u) = v ↔ _
    rw [← hv, hi.eq_iff, funext_iff]
    simp only [Matrix.mulVec_diagonal]
  constructor
  · intro h s hn
    obtain ⟨t, ht, hs, hne⟩ := circle_character hn
    have h' := (he t ht hs).mp (h t ht hs) s
    by_contra hz
    exact hne (mul_right_cancel₀ hz (h'.trans (one_mul _).symm))
  · intro h t ht hs
    apply (he t ht hs).mpr
    intro s
    by_cases hz : weight w a s = 0
    · rw [hz, zpow_zero, one_mul]
    · rw [show u s = 0 from h s hz, mul_zero]

/-- The fixed-vector criterion using the norm to describe the circle. -/
theorem unit_circle_fixed_iff (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0)
    (v : Word r m k → ℂ) :
    (∀ t : ℂ, ‖t‖ = 1 → (rho m k (torusOperator w a B t)).mulVec v = v) ↔
      ∀ s, weight w a s ≠ 0 → (rho m k B⁻¹).mulVec v s = 0 := by
  simp only [norm_one_iff_star_inv, and_imp]
  exact circle_fixed_iff w a hB v

end ZilberPink.Coordinates.Tensor
