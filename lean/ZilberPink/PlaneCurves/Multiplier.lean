import ZilberPink.HeckeRatio.Bounds
import ZilberPink.HeckeRatio.Parameter

namespace ZilberPink.RatioLog
noncomputable section
theorem multiplier_budget (X : ℝ) (hX : 1 ≤ X) {D : ℕ} (hd : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (u : K),
      IsIntegral ℤ ((D:K)*u) → (∀ σ : K →+* ℂ, ‖σ u‖ ≤ X*(N:ℝ)^12) →
        ∃ k : ℕ, (k:ℝ) ≤ C*(Module.finrank ℚ K:ℝ)*(1+Real.log N) ∧
          Bounded u k k ∧ X*N ≤ (2:ℝ)^k := by
  have hD : (1:ℝ) ≤ D := Nat.one_le_cast.mpr hd
  obtain ⟨L,hL,hl⟩ := binary_budget ((D:ℝ)*X) (one_le_mul_of_one_le_of_one_le hD hX) 0
  refine ⟨1+L,le_add_of_nonneg_right hL,fun N hN K _ u hu hv => ?_⟩
  obtain ⟨m,_,hm,h₁⟩ := hl N hN
  let d := Module.finrank ℚ K
  let k := d+m
  have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have hN' : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have he : (N:ℝ) ≤ (N:ℝ)^12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hN' (show 1 ≤ 12 by decide)
  have hp := Real.log_nonneg hN'
  have hb : (D:ℝ)*X*(N:ℝ)^12 ≤ (2:ℝ)^k :=
    hm.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))
  refine ⟨k,?_,⟨K,inferInstance,u,rfl,Nat.le_add_right ..,D,hd,?_,hu,?_⟩,?_⟩
  · have h₂ := le_mul_of_one_le_left (show 0 ≤ L*(1+Real.log N) by positivity) hd'
    change (↑(d+m):ℝ) ≤ (1+L)*d*(1+Real.log N)
    rw [Nat.cast_add]
    nlinarith only [h₁,h₂,mul_nonneg (show (0:ℝ) ≤ d by positivity) hp]
  · have h₂ : (D:ℝ) ≤ (2:ℝ)^k := calc
      _ ≤ (D:ℝ)*X := le_mul_of_one_le_right (by positivity) hX
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) (hN'.trans he)).trans hb
    exact_mod_cast h₂
  · intro σ
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    rw [mul_assoc] at hb
    exact (mul_le_mul_of_nonneg_left (hv σ) (by positivity)).trans hb
  exact (mul_le_mul (le_mul_of_one_le_left (by positivity) hD) he (by positivity) (by positivity)).trans hb

end
end ZilberPink.RatioLog

/-!
# Algebraic size of a normalized discriminant at a Hecke match
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open NumberField Precision.LineApprox
noncomputable section

/-- Simultaneous bounds in every valuation ring and at every
complex conjugate for a projectively normalized scale. -/
def Weights (D : ℕ) (A : ℝ) (x y r : ℂ) : Prop :=
  (∀ (S : ValuationSubring ℂ) (v : ℂ), v ∈ S → v*y ∈ S → v*((D:ℂ)*r) ∈ S ∧ v*((D:ℂ)*r)*x ∈ S) ∧
    ∀ σ : ℂ ≃+* ℂ, ‖σ r‖*max ‖σ x‖ 1 ≤ A*max ‖σ y‖ 1

theorem weighted_parameter {D : ℕ} (hD : 0 < D) (A L : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : IntermediateField ℚ ℂ) [NumberField F] {M : MatZ} {N : ℕ} {z β : ℂ},
      0 < N → M.det = N → 0 < z.im → Andre.j z ∉ Andre.singular →
      Delta.J z ∈ F → Delta.J (frac M z) ∈ F → β ∈ F →
      Weights D A (Delta.J z) (Delta.J (frac M z)) β →
      ∃ k : ℕ, (k:ℝ) ≤ C*(Module.finrank ℚ F:ℝ)*(1+Real.log N) ∧
        RatioLog.Bounded ((N:ℂ)^12*slash M z * β) k k ∧ L*N ≤ (2:ℝ)^k := by
  obtain ⟨G,hG,hg⟩ := target_conjugate_bound
  let X := max L (max 1 (G*A))
  obtain ⟨C,hC,h⟩ := RatioLog.multiplier_budget X ((le_max_left ..).trans (le_max_right ..)) hD
  refine ⟨C,hC,?_⟩
  intro F _ M N z β hN hM hz ho hx hy hr he
  obtain ⟨hi,hb⟩ := he
  let x : F := ⟨_,hx⟩
  let y : F := ⟨_,hy⟩
  have hp : 0 < M.det := by rw [hM];exact_mod_cast hN
  let t : F := ⟨_,slash_mem_field F hp hz (fun h => ho ⟨z,⟨hz,h⟩,rfl⟩) hx hy⟩
  let r : F := ⟨β,hr⟩
  let u := (N:F)^12*t*r
  have hu : IsIntegral ℤ ((D:F)*u) := by
    apply (isIntegral_algebraMap_iff (algebraMap F ℂ).injective).mp
    change IsIntegral ℤ ((D:ℂ)*((N:ℂ)^12*slash M z*(r:ℂ)))
    rw [mul_comm _ (r:ℂ),←mul_assoc]
    exact integral_of_comparison hN hM hz hi
  have ht (σ : F →+* ℂ) : ‖σ u‖ ≤ X*(N:ℝ)^12 := by
    obtain ⟨τ,hτ⟩ := aut_embeddings (algebraMap F ℂ) σ
    have hp' := hg F x y t M z hp hz rfl rfl rfl σ
    have hm : ‖σ r‖*max ‖σ x‖ 1 ≤ A*max ‖σ y‖ 1 := by
      rw [←hτ,←hτ,←hτ];exact hb τ
    have hv : ‖σ t‖*‖σ r‖ ≤ G*A := by
      apply le_of_mul_le_mul_right _ (show 0 < max ‖σ y‖ 1 from zero_lt_one.trans_le (le_max_right ..))
      nlinarith only [mul_le_mul_of_nonneg_left hm hG.le,mul_le_mul_of_nonneg_left hp' (norm_nonneg (σ r))]
    unfold u
    rw [map_mul,map_mul,map_pow,map_natCast,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_right (hv.trans ((le_max_right ..).trans (le_max_right ..))) (by positivity)
  obtain ⟨k,hk,he,hl⟩ := h N hN F u hu ht
  exact ⟨k,hk,he,(mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans hl⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
