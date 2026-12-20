import ZilberPink.ComparisonImagesSpan
import ZilberPink.LieSubpower

/-!
# Hodge basis heights under a projection of point Lie spaces

The map of matrices is fixed. There is no arithmetic or
equivariance hypothesis on its coefficients.
-/

namespace ZilberPink.Coordinates.IntegralImages

open Tensor
noncomputable section

theorem mul_pow_le {v : ℕ} (hv : 2 ≤ v) (d k : ℕ) : d * v^k ≤ v^(d+k) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hv _))

theorem add_mul_le (c x : ℕ) : 2+c*x ≤ (2+x)^(c+2) := by
  have h : 2+c*x ≤ (c+1)*(2+x)^1 := by simp only [pow_one]; nlinarith
  exact h.trans (mul_pow_le (by omega) _ _)

private theorem absorb (C : ℝ) (d : ℕ) :
    ∃ k : ℕ, ∀ {v : ℕ}, 2 ≤ v → C*(v:ℝ)^d ≤ (v^k:ℕ) := by
  obtain ⟨a,ha⟩ := exists_nat_ge C
  refine ⟨a+d,fun {v} hv => (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_⟩
  exact_mod_cast mul_pow_le hv a d

variable {r s : ℕ}

theorem boundedSpan_point (w : ℤ) (a : Fin r → ℤ) :
    ∃ k : ℕ, ∀ {Q B} (hB : Polarized w a Q B),
      BoundedSpan (lieSpace (rational_pointGroup w a B hB.basis)) ((2+pointBasisHeight w a B)^k) := by
  let p := basisFormats r (MatrixWords.characterDegree w a)
  obtain ⟨C,d,hC,h⟩ := uniform_integral_lie_basis r p.1 (3*p.2)
  obtain ⟨k,hk⟩ := absorb C d
  refine ⟨k,fun {Q B} hB => ?_⟩
  let b := pointBasisHeight w a B
  obtain ⟨D,hm,he,hv⟩ := detector_of_pointBasisHeight hB
  obtain ⟨l,_,T,_,hs,ht⟩ := h (rational_pointGroup w a B hB.basis) D hm.le he b (Nat.cast_nonneg _) hv
  refine ⟨Fin l,T,hs,fun i j t => (ht i j t).trans (le_trans ?_ (hk (Nat.le_add_right 2 b)))⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  simp only [Nat.cast_add,Nat.cast_ofNat]
  linarith

theorem basisHeight_of_boundedSpan (s m k u : ℕ) :
    ∃ N : ℕ, ∀ {w : ℤ} {a : Fin s → ℤ} {Q B} (hB : Polarized w a Q B) {v : ℕ}, 2 ≤ v →
      BoundedSpan (lieSpace (rational_pointGroup w a B hB.basis)) (v^u) →
      basisHeight w a B m k ≤ v^N := by
  obtain ⟨C,d,hC,h⟩ := uniform_basisHeight_of_lie_span s m k
  obtain ⟨N,hN⟩ := absorb C ((u+1)*d)
  refine ⟨N,?_⟩
  rintro w a Q B hB v hv ⟨I,T,hs,hT⟩
  have h₁ : 1+v^u ≤ v^(u+1) := by
    rw [pow_succ]
    have hh : 1 ≤ v^u := one_le_pow₀ (by omega)
    exact (show 1+v^u ≤ v^u*2 by omega).trans (Nat.mul_le_mul_left _ hv)
  have h₂ : 1+(v^u:ℕ) ≤ (v:ℝ)^(u+1) := by exact_mod_cast h₁
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (h hB T hs _ (Nat.cast_nonneg _) hT).trans
  apply le_trans _ (hN hv)
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ d) hC.le

theorem basisHeight_map (L : Mat r →ₗ[ℂ] Mat s) (w : ℤ) (a : Fin r → ℤ) (m k : ℕ) :
    ∃ N : ℕ, ∀ {Q B} (hB : Polarized w a Q B) {w' : ℤ} {a' : Fin s → ℤ} {Q' B'}
      (hB' : Polarized w' a' Q' B'),
      (lieSpace (rational_pointGroup w a B hB.basis)).map L = lieSpace (rational_pointGroup w' a' B' hB'.basis) →
      basisHeight w' a' B' m k ≤ (2+pointBasisHeight w a B)^N := by
  obtain ⟨c,hc⟩ := boundedSpan_map L
  obtain ⟨d,hd⟩ := boundedSpan_point w a
  obtain ⟨N,hN⟩ := basisHeight_of_boundedSpan s m k (c+d)
  refine ⟨N,fun {Q B} hB {w' a' Q' B'} hB' he => ?_⟩
  apply hN hB' (Nat.le_add_right ..)
  rw [← he]
  apply (hc _ (hd hB) ?_).mono (mul_pow_le (Nat.le_add_right ..) c d)
  rw [he]
  exact fun σ _ hv => (rational_pointGroup w' a' B' hB'.basis).map_mem_lie σ hv

end
end ZilberPink.Coordinates.IntegralImages
