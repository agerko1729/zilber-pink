import ZilberPink.PointBasisHeight
import ZilberPink.IntegralLowHeight
import ZilberPink.ZLTests

/-!
# Integral line detectors in a prescribed budget
-/

namespace ZilberPink.Coordinates.Tensor

open Filter MvPolynomial Precision
noncomputable section

variable {r m k : ℕ}

/-- An actual line detector of fixed format, with bounded entries. -/
def DetectsWithin (v : Word r m k → ℂ) (G : Set (Mat r)) (H : ℕ) : Prop :=
  IntegralVec v ∧ v ≠ 0 ∧ (∀ i, ‖v i‖ ≤ (H : ℝ)) ∧
    ∀ T, T ∈ G ↔ T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho m k T).mulVec v = c • v

theorem exists_detectsWithin {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} (hB : Polarized w a Q B) {H : ℕ} (hh : pointBasisHeight w a B ≤ H) :
    let f := basisFormats r (MatrixWords.characterDegree w a)
    ∃ k : Fin (3*f.2+1), ∃ v : Word r f.1 k.val → ℂ, DetectsWithin v (pointGroup w a B) H := by
  obtain ⟨D,hm,hk,hv⟩ := detector_of_pointBasisHeight hB
  refine ⟨⟨D.k,Nat.lt_succ_of_le hk⟩,?_⟩
  rw [← hm]
  exact ⟨D.v,D.integral,D.ne,fun j => (hv j).trans (Nat.cast_le.mpr hh),D.detects⟩

theorem lowHeight_scalar_of_integral {l : Filter ℕ} {u : ℕ → ℕ}
    (hu : Tendsto u l atTop) (n : ℕ) (v : ℕ → ℂ)
    (h : ∀ᶠ a in l, (∃ j : ℤ, (j : ℂ) = v a) ∧ ‖v a‖ ≤ (u a : ℝ)) :
    LowHeight l u (fun a => C (σ := Fin n) (v a)) := by
  let b := fun a => ⌊Real.logb 2 (u a : ℝ)⌋₊ + 1
  have hb : Subpower l b u := (subpower_floor_logb_two hu).add hu (subpower_const hu 1)
  refine ⟨b,b,b,hb,hb,hb,?_⟩
  filter_upwards [h,hu.eventually (eventually_ge_atTop 1)] with a ha hu'
  obtain ⟨⟨z,hz⟩,hh⟩ := ha
  have hh' : Real.log (u a : ℝ) ≤ (b a : ℝ) * Real.log 2 := by
    apply (div_le_iff₀ (Real.log_pos one_lt_two)).mp
    rw [Real.log_div_log]
    exact (Nat.lt_succ_floor _).le
  refine ⟨ℚ,inferInstance,inferInstance,algebraMap ℚ ℂ,C (z : ℚ),?_,?_,?_,?_⟩
  · rw [Module.finrank_self]
    exact Nat.le_add_left _ _
  · rw [totalDegree_C]
    exact Nat.zero_le _
  · intro e
    rw [coeff_C]
    split
    · rw [logHeight_intCast,hz,Module.finrank_self,Nat.cast_one,mul_one]
      exact (Real.log_le_log (zero_lt_one.trans_le (le_max_right _ _))
        (max_le hh (Nat.one_le_cast.mpr hu'))).trans hh'
    · rw [Height.logHeight₁_zero]
      positivity
  rw [map_C,map_intCast,hz]

end
end ZilberPink.Coordinates.Tensor
