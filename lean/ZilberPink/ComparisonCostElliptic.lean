import ZilberPink.ComparisonCostScalar
import ZilberPink.EllipticModularLifts

/-!
# Discriminant bounds without a field of definition for the period map

At a CM point the modular invariant is algebraic. Its cost
is controlled by the complex graph, and one conjugate gives
the exponential lower bound at the principal form.
-/

namespace ZilberPink.Legendre

open Set Precision Coordinates
noncomputable section

theorem log_norm_of_arithmeticCost {z : ℂ} {b : ℕ}
    (hz : Locus.ArithmeticCost (fun _ : Fin 1 => z) b b) (σ : ℂ ≃+* ℂ) :
    Real.log (max 1 ‖σ z‖) ≤ 2*(b:ℝ)^2 := by
  obtain ⟨J,hJ,_,hm,hd,hh⟩ := hz
  letI := hJ
  let t : J := ⟨z,hm 0⟩
  have ht := parameterCost_le hd (hh J le_rfl (fun _ => t) rfl 0)
  have he := HeightBox.norm_embedding_le_mulHeight₁ (σ.toRingHom.comp (algebraMap J ℂ)) t
  have h : Real.log (max 1 ‖σ z‖) ≤ Height.logHeight₁ t :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left ..)) (max_le (Height.one_le_mulHeight₁ t) he)
  exact (h.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans ht

theorem discriminant_of_invariant_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : ℂ} {m b : ℕ}, z ∈ CM.primitivePoints m → 1 ≤ b →
      Locus.ArithmeticCost (fun _ : Fin 1 => Delta.J z + 768) b b → (m:ℝ) ≤ C*(b:ℝ)^4 := by
  obtain ⟨A,hA,h⟩ := Delta.principal_log_lower 768
  refine ⟨(A+2)^2,by positivity,?_⟩
  intro z m b hz hb hc
  obtain ⟨τ,hτ⟩ := Delta.conjugate_principal hz
  have hj := log_norm_of_arithmeticCost hc τ
  rw [map_add,map_ofNat,hτ] at hj
  have ht : A ≤ A * (b:ℝ)^2 :=
    le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hb))
  have hs : Real.sqrt m ≤ (A+2)*(b:ℝ)^2 := by linarith only [h m,hj,ht]
  calc
    _ = (Real.sqrt m)^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    _ ≤ ((A+2)*(b:ℝ)^2)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _
    _ = _ := by ring

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem discriminant_of_upperCharts (U : UpperCharts M) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ x : X, Chow.DefinedOverAlgebraics M.chow {x} →
      ∀ {m : ℕ} {z : ℂ}, z ∈ CM.primitivePoints m → Delta.J z + 768 = U.jValue x → m ≤ pointBudget M x ^ N := by
  obtain ⟨k,hk⟩ := hM.algebraic_value_budget (U.isClosed_jValue_graph hs)
  obtain ⟨C,_,hC⟩ := discriminant_of_invariant_cost
  obtain ⟨N,hN⟩ := CM.absorb_constant C (k*4)
  refine ⟨N,fun x hx {m z} hz he => ?_⟩
  have hi : IsIntegral ℚ (Delta.J z) := (Delta.integral_points (CM.primitivePoints_subset _ hz)).tower_top
  have ha : IsAlgebraic ℚ (768 : ℂ) := by simpa using (isAlgebraic_algebraMap (A := ℂ) (768 : ℚ))
  have ht := hk x hx (he ▸ hi.isAlgebraic.add ha)
  rw [← he] at ht
  have hb := two_le_pointBudget M x
  apply hN hb
  simpa only [Nat.cast_pow,pow_mul] using hC hz (one_le_pow₀ (by omega)) ht

theorem Parameter.discriminantBound_of_stable (A : Parameter M) (hs : M.Smooth)
    (hM : M.StableOverAlgebraics) : A.HasDiscriminantBound := by
  obtain ⟨N,hN⟩ := discriminant_of_upperCharts A.charts hs hM
  exact ⟨N,fun x hx m hm => hN x hx hm.2 rfl⟩

end
end ZilberPink.Legendre
