import ZilberPink.ABQMonodromy
import ZilberPink.ABQShift

/-!
# A common shift chosen before the measurements

Given a polynomial bound for the relative index of the
supplied matrix images, a shift of bounded normalized
length clears every enlargement at that parameter.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

theorem subgroupCost_mono (q t : ℕ) {N M : ℕ} (h : N ≤ M) : subgroupCost q N t ≤ subgroupCost q M t := by
  unfold subgroupCost
  gcongr

theorem digits_cost_le (q a t k : ℕ) (hk : 2 ≤ k) :
    digits k (subgroupCost q (k^a) t) ≤ ((2*q+t)*q+a*q^2 : ℕ) := by
  have hb : 2^subgroupCost q (k^a) t ≤ k^((2*q+t)*q+a*q^2) := calc
    _ ≤ 2^((2*q+t)*q)*(k^a)^(q^2) := pow_cost_le _ _ _ (pow_ne_zero _ (by omega))
    _ ≤ k^((2*q+t)*q)*(k^a)^(q^2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
    _ = _ := by rw [← pow_mul,← pow_add]
  have hr : (2:ℝ)^subgroupCost q (k^a) t ≤ (k:ℝ)^((2*q+t)*q+a*q^2) := by exact_mod_cast hb
  have h := Real.log_le_log (by positivity) hr
  rw [Real.log_pow,Real.log_pow] at h
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < k by omega)))).mpr h

end
end ZilberPink.DyadicOrbit

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

open Module RationalLocus DyadicOrbit DyadicOrbit.MatrixRows

variable {V hs z}

theorem FullMonodromyLie.uniform_shift (h : V.FullMonodromyLie hs z) (x : X) (d a : ℕ) :
    ∃ (b : ℕ) (s : ℕ → ℕ), ∀ k : ℕ, 2 ≤ k → digits k (s k) ≤ b ∧
      ∀ {Γ : Type} [Group Γ] (τ : Γ →* Square ℤ_[2] r),
        (∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] (V.genericGroup x)) →
        let N := τ.toHomUnits.range.relIndex (V.dyadicLoops hs x).toHomUnits.range
        N ≠ 0 → N ≤ k^a → (action τ d).Clears (s k) := by
  let q := finrank ℂ (Jets.groupPolynomials (V.genericGroup x) d)
  obtain ⟨t,ht⟩ := h.uniform_dyadic_index x d
  refine ⟨(2*q+t)*q+a*q^2,fun k => subgroupCost q (k^a) t,fun k hk =>
    ⟨digits_cost_le q a t k hk,fun τ hτ hi hb => ?_⟩⟩
  apply (action τ d).clears_of_bound (separates τ d)
  exact (ht τ hτ hi).trans (Nat.pow_le_pow_right (by decide) (subgroupCost_mono q t hb))

end
end ZilberPink.Coordinates.Variation
