import ZilberPink.ComparableEndsLevel
import ZilberPink.ACQBounds
import ZilberPink.ADENorm

/-! # Changing a weight basis in a Hodge metric estimate -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open DiskMetric Matrix Set Module

variable {r : ℕ} {N M B : Mat r} (D : Chains N) (E : Chains M)
    {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {C t : ℝ}

def Upper (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) (t C : ℝ) : Prop :=
  ∀ u, star u = u → sq w a Q B u ≤ C * D.normSq t u

theorem upper_columns (hB : Polarized w a Q B) (hs : ∀ s, sq w a Q B (D.B s) ≤ C * t^D.grade s) :
    D.Upper w a Q B t (2^(Fintype.card D.Index)*C) := by
  intro u _
  have hu := sq_finite_sum hB (fun s => D.B.repr u s • D.B s) Finset.univ
  rw [D.B.sum_repr] at hu
  refine hu.trans ?_
  rw [mul_assoc,Chains.normSq,Finset.mul_sum _ _ C]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
  rw [sq_smul,Basis.coord_apply]
  exact (mul_le_mul_of_nonneg_left (hs s) (by positivity)).trans_eq (by ring)

theorem column_weight (s : D.Index) : D.B s ∈ D.level (D.grade s) := by
  refine (D.mem_level _ _).mpr fun t ht => ?_
  have h : s ≠ t := by rintro rfl; exact ht.ne rfl
  simp [Basis.coord_apply,h]

theorem column_comparison (he : ∀ j, D.level j ≤ E.level j) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 1 ≤ t → ∀ s : D.Index, E.normSq t (D.B s) ≤ L * t^D.grade s := by
  obtain ⟨A,hA⟩ := (finite_range fun s => E.normSq 1 (D.B s)).bddAbove
  refine ⟨max A 1,zero_lt_one.trans_le (le_max_right ..),fun t ht s => ?_⟩
  have h := he _ (D.column_weight s)
  have hh : E.normSq t (D.B s) ≤ t^D.grade s * E.normSq 1 (D.B s) := by
    simp only [normSq,_root_.one_zpow,one_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hv : E.grade i ≤ D.grade s
    · exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ ht hv) (by positivity)
    simp [(E.mem_level _ _).mp h i (lt_of_not_ge hv)]
  rw [mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left ((hA (mem_range_self s)).trans (le_max_left ..)) (by positivity))

theorem upper_comparison (hr : N.map (starRingEnd ℂ) = N) (he : ∀ j, D.level j ≤ E.level j) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} {C t : ℝ},
      Polarized w a Q B → 1 ≤ t → 0 ≤ C → E.Upper w a Q B t C → D.Upper w a Q B t (L*C) := by
  obtain ⟨L,hL,hl⟩ := D.column_comparison E he
  refine ⟨2^(Fintype.card D.Index)*L,by positivity,?_⟩
  intro a w Q B C t hB ht hc he
  rw [mul_assoc]
  apply D.upper_columns hB
  intro s
  exact ((he _ (D.real_basis hr s)).trans (mul_le_mul_of_nonneg_left (hl t ht s) hc)).trans_eq (by ring)

end ZilberPink.Coordinates.WeightEstimate.Chains
