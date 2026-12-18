import ZilberPink.PeriodZero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# Dimension bound from the Hodge flag

In a splitting frame the quotient by the flag stabilizer is detected
by entries with strictly smaller target than source Hodge index.
We count all negative differences of indices, without a restriction to
horizontality or to any particular Mumford–Tate group.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

/-- Matrix positions lowering the Hodge filtration. -/
def lowerEntries (a : Fin r → ℤ) : Finset (Fin r × Fin r) :=
  Finset.univ.filter (fun ij => a ij.1 < a ij.2)

/-- Extract the filtration-lowering entries after changing to the
splitting frame. The indices need not be in increasing order. -/
noncomputable def lowerCoordinates (a : Fin r → ℤ) (B : Mat r) :
    Mat r →ₗ[ℂ] (lowerEntries a → ℂ) where
  toFun T ij := (B⁻¹ * T * B) ij.val.1 ij.val.2
  map_add' T U := by
    funext ij
    simp [mul_add, add_mul]
  map_smul' c T := by
    funext ij
    simp

/-- In an invertible frame the kernel is exactly the parabolic. -/
theorem lowerCoordinates_eq_zero_iff (a : Fin r → ℤ) (B T : Mat r) (hB : IsUnit B.det) :
    lowerCoordinates a B T = 0 ↔ T ∈ parabolic a B := by
  constructor
  · rintro h p v ⟨u, hu, rfl⟩
    apply (mem_step_iff a B hB p _).2
    intro i hi
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change ∑ j, (B⁻¹ * T * B) i j * u j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : p ≤ a j
    · have hij : (i, j) ∈ lowerEntries a := by
        simp only [lowerEntries, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (lt_of_not_ge hi).trans_le hj
      have hz : (B⁻¹ * T * B) i j = 0 := congrFun h ⟨(i, j), hij⟩
      rw [hz, zero_mul]
    · rw [hu j hj, mul_zero]
  · intro h
    funext ij
    obtain ⟨⟨i, j⟩, hij⟩ := ij
    have hi : ¬ a j ≤ a i := not_le_of_gt (Finset.mem_filter.mp hij).2
    have hm := h (a j) _ (column_mem_step a B j)
    have hz := (mem_step_iff a B hB (a j) _).1 hm i hi
    rw [Matrix.mulVec_mulVec] at hz
    exact hz

theorem independentMod_parabolic_bound {k : ℕ} {a : Fin r → ℤ} {B : Mat r}
    {S : Set (Mat r)} (hB : IsUnit B.det) (h : independentMod k S (parabolic a B)) :
    k ≤ (lowerEntries a).card := by
  obtain ⟨T, _, hT⟩ := h
  have hli : LinearIndependent ℂ (fun i => lowerCoordinates a B (T i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hp : (∑ j, c j • T j) ∈ parabolic a B := by
      apply (lowerCoordinates_eq_zero_iff a B _ hB).1
      simpa only [map_sum, map_smul] using hc
    exact congrFun (hT c hp) i
  simpa only [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] using
    hli.fintype_card_le_finrank

theorem lowerEntries_two (a : Fin 2 → ℤ) : (lowerEntries a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨i, j⟩ h ⟨u, v⟩ h'
  simp only [lowerEntries, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
  fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;> simp_all <;> omega

namespace Variation

variable {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

/-- The full orbit dimension is bounded by the dimension of the flag variety. -/
theorem domain_le_lowerEntries (V : Variation M r) (Z : Subvariety X) :
    V.data.a Z ≤ (lowerEntries V.label).card := by
  classical
  apply Int.ofNat_le.mpr
  change maxRank r (V.domainTest (Z : Set X)) ≤ (lowerEntries V.label).card
  by_cases h : maxRank r (V.domainTest (Z : Set X)) = 0
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨x, _, hx⟩ := Nat.findGreatest_of_ne_zero (P := V.domainTest (Z : Set X))
      (n := r * r) rfl h
    exact independentMod_parabolic_bound
      (isUnit_iff_ne_zero.mpr (V.polarized x x (V.covers x)).basis) hx

/-- An arbitrary rank-two variation has orbit dimension at most one. -/
theorem domain_le_one (V : Variation M 2) (Z : Subvariety X) : V.data.a Z ≤ 1 :=
  (V.domain_le_lowerEntries Z).trans (Int.ofNat_le.mpr (lowerEntries_two V.label))

end Variation
end ZilberPink.Coordinates
