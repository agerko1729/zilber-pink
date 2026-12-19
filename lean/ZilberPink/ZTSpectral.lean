import ZilberPink.ZKEigen

/-!
# A trace bound from an entrywise exponential growth estimate

The prefactors can depend on both indices. Only
the common exponential rate enters the trace bound.
-/

namespace ZilberPink.Energy.Hermitian

open Matrix

variable {r : ℕ} {A : Mat r}

theorem PolynomialGrowth.trace_bound (h : PolynomialGrowth A) : ‖A.trace‖ ≤ r := by
  have hb (s : Multiset ℂ) (hh : ∀ x ∈ s, ‖x‖ ≤ 1) : ‖s.sum‖ ≤ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm (s.card : ℝ)]
      exact (norm_add_le _ _).trans (add_le_add (hh a (Multiset.mem_cons_self _ _))
        (ih fun b hb => hh b (Multiset.mem_cons_of_mem hb)))
  have ht := hb A.charpoly.roots fun _ hx => h.root_le_one (Polynomial.isRoot_of_mem_roots hx)
  rw [trace_eq_sum_roots_charpoly]
  simpa only [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin] using ht

def ExponentialGrowth (A : Mat r) (t : ℝ) : Prop :=
  ∀ i j, ∃ C : ℝ, ∀ n : ℕ, ‖(A ^ n) i j‖ ≤ C * t ^ n

theorem ExponentialGrowth.trace_bound {t : ℝ} (h : ExponentialGrowth A t) (ht : 0 < t) :
    ‖A.trace‖ ≤ r * t := by
  have hh : PolynomialGrowth (t⁻¹ • A) := by
    intro i j
    obtain ⟨C, hc⟩ := h i j
    refine ⟨C, 0, fun n => ?_⟩
    rw [smul_pow, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr ht) _),
      inv_pow, inv_mul_le_iff₀ (pow_pos ht _), pow_zero, mul_one, mul_comm]
    exact hc n
  have hb := hh.trace_bound
  rw [trace_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_comm] at hb
  exact hb

end ZilberPink.Energy.Hermitian
