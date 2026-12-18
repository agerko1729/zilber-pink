import ZilberPink.FilteredDetector
import ZilberPink.PeriodFrame

/-!
# Eliminating the filtration-lowering entries of a moving frame

Given a matrix near the identity, keep only columns of higher
weight than a given row, taking the remaining columns from the
identity. The corresponding row of the inverse performs exactly
the elimination needed for that row. In every tensor power this
change of coordinates is the identity plus terms of lower weight.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ}

namespace LowerGauge

variable (a : Fin r → ℤ)

private def columns (i : Fin r) (N : Mat r) : Mat r :=
  fun l j => if a i < a j then N l j else (1 : Mat r) l j

@[simp] private theorem columns_one (i : Fin r) : columns a i 1 = 1 := by
  ext l j
  simp [columns]

/-- Each row is obtained by inverting a different matrix. -/
noncomputable def eliminate (N : Mat r) : Mat r := fun i j => (columns a i N)⁻¹ i j

@[simp] theorem eliminate_one : eliminate a 1 = 1 := by
  ext i j
  simp [eliminate]

theorem analytic_eliminate {N : Vec d → Mat r} (hN : ∀ i j, AnalyticAt ℂ (fun t => N t i j) 0)
    (h₀ : N 0 = 1) :
    (∀ i j, AnalyticAt ℂ (fun t => eliminate a (N t) i j) 0) ∧
      ∀ᶠ t in 𝓝 0, (∀ i j, a j ≤ a i → eliminate a (N t) i j = (1 : Mat r) i j) ∧
        (∀ i j, a i < a j → (eliminate a (N t) * N t) i j = 0) := by
  have hc (i l j) : AnalyticAt ℂ (fun t => columns a i (N t) l j) 0 := by
    unfold columns
    split
    · exact hN l j
    · exact analyticAt_const
  have hd (i) : (columns a i (N 0)).det ≠ 0 := by simp [h₀]
  refine ⟨fun i j => analytic_inverse_frame (hc i) (hd i) i j, ?_⟩
  have hm : ∀ᶠ t in 𝓝 0, ∀ i, (columns a i (N t)).det ≠ 0 :=
    eventually_all.mpr fun i => (analytic_det_frame (hc i)).continuousAt.eventually_ne (hd i)
  filter_upwards [hm] with t ht
  have he (i j : Fin r) : (eliminate a (N t) * columns a i (N t)) i j = (1 : Mat r) i j := by
    change ((columns a i (N t))⁻¹ * columns a i (N t)) i j = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ht i))]
  constructor
  · intro i j hij
    have h := he i j
    simp only [Matrix.mul_apply, columns, if_neg hij.not_gt] at h
    change (eliminate a (N t) * 1) i j = _ at h
    rwa [mul_one] at h
  · intro i j hij
    have hn : i ≠ j := fun e => hij.ne (congrArg a e)
    simpa only [Matrix.mul_apply, columns, if_pos hij, Matrix.one_apply, if_neg hn] using he i j

end LowerGauge

namespace Tensor

private theorem eq_or_sum_lt {I J : Type} [Fintype I] (l : J → ℤ) (x y : I → J)
    (h : ∀ i, x i = y i ∨ l (x i) < l (y i)) :
    x = y ∨ (∑ i, l (x i)) < ∑ i, l (y i) := by
  by_cases he : ∀ i, x i = y i
  · exact Or.inl (funext he)
  push Not at he
  obtain ⟨j, hj⟩ := he
  right
  apply Finset.sum_lt_sum
  · intro i _
    rcases h i with h' | h'
    · rw [h']
    · exact h'.le
  · exact ⟨j, Finset.mem_univ j, (h j).resolve_left hj⟩

variable {m k : ℕ} {a : Fin r → ℤ} {N : Mat r} {w : ℤ}

private theorem eq_or_label_lt (hN : ∀ i j, a j ≤ a i → N i j = (1 : Mat r) i j)
    {x y : Slot r m} (h : act m N x y ≠ 0) : x = y ∨ label w a x < label w a y := by
  apply eq_or_sum_lt (fun z : Option (Fin r) => z.elim 0 fun i => 2 * a i - w) x y
  intro i
  have hp : pad N (x i) (y i) ≠ 0 := fun he => h (Finset.prod_eq_zero (Finset.mem_univ i) he)
  generalize x i = u at hp ⊢
  generalize y i = v at hp ⊢
  rcases u with _ | u <;> rcases v with _ | v
  · exact Or.inl rfl
  · exact (hp rfl).elim
  · exact (hp rfl).elim
  · by_cases he : u = v
    · exact Or.inl (congrArg some he)
    right
    have hl : a u < a v := lt_of_not_ge fun hn => hp (by simp [pad, hN u v hn, he])
    change 2 * a u - w < 2 * a v - w
    omega

theorem rho_eq_or_weight_lt (hN : ∀ i j, a j ≤ a i → N i j = (1 : Mat r) i j)
    {x y : Word r m k} (h : rho m k N x y ≠ 0) : x = y ∨ weight w a x < weight w a y := by
  apply eq_or_sum_lt (fun z : Slot r m × Slot r m => label w a z.1) x y
  intro i
  have hp : Stack.block (act m N) (x i) (y i) ≠ 0 :=
    fun he => h (Finset.prod_eq_zero (Finset.mem_univ i) he)
  have he : (x i).2 = (y i).2 := by by_contra hn; exact hp (by simp [Stack.block, hn])
  rw [Stack.block, if_pos he] at hp
  rcases eq_or_label_lt (w := w) hN hp with hf | hf
  · exact Or.inl (Prod.ext hf he)
  · exact Or.inr hf

theorem rho_diag_eq_one (hN : ∀ i, N i i = 1) (x : Word r m k) : rho m k N x x = 1 := by
  have hp (i : Option (Fin r)) : pad N i i = 1 := by cases i <;> simp [pad, hN]
  simp [rho, Plucker.power, Stack.block, act, hp]

/-- A purely weighted vector that stays above its initial weight
under a lowering unipotent operator is fixed. -/
theorem fixed_of_lowering (hN : ∀ i j, a j ≤ a i → N i j = (1 : Mat r) i j)
    {v : Word r m k → ℂ} {b : ℤ} (hv : ∀ x, weight w a x ≠ b → v x = 0)
    (hu : ∀ x, weight w a x < b → (rho m k N).mulVec v x = 0) :
    (rho m k N).mulVec v = v := by
  have hd (i) : N i i = 1 := by simp [hN i i le_rfl]
  funext x
  by_cases hx : weight w a x < b
  · rw [hu x hx, hv x hx.ne]
  change ∑ y, rho m k N x y * v y = v x
  rw [Finset.sum_eq_single x, rho_diag_eq_one hd, one_mul]
  · intro y _ hy
    by_cases hn : rho m k N x y = 0
    · rw [hn, zero_mul]
    · have hlt := (rho_eq_or_weight_lt (w := w) hN hn).resolve_left hy.symm
      rw [hv y (by omega), mul_zero]
  · simp

end Tensor
end ZilberPink.Coordinates
