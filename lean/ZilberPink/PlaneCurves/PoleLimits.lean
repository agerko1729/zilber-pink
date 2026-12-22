import ZilberPink.PlaneCurves.Fibers
import ZilberPink.PlaneCurves.Separation
import ZilberPink.HeckeRatio.FinitePlaces

/-!
# Logarithmic height from incompatible CM limits at the pole

The matching partner of the pole must have integral limits.
The two coordinates of the other match must have CM limits in
disjoint classes. The two matches may share a coordinate.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Precision.LineApprox IncidenceCount
noncomputable section

def Apart (F G : Fiber) : Prop :=
  (∀ i, F.a i ∈ Andre.singular) ∧ (∀ i, G.a i ∈ Andre.singular) ∧
    ∀ i j, ¬relatedJ (F.a i) (G.a j)

theorem Apart.bound {F G : Fiber} (h : Apart F G) :
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ ∀ {x u v : ℂ} {N : ℕ},
      F.On x u → G.On x v → 0 < N → Correspondence N u v →
      ∀ σ : ℂ ≃+* ℂ, max ‖σ x‖ 1 ≤ C*(N:ℝ)^k := by
  obtain ⟨A,hA,ha⟩ := F.away (fun i => singular_alg (h.1 i))
  obtain ⟨B,hB,hb⟩ := G.away (fun i => singular_alg (h.2.1 i))
  obtain ⟨C,k,hC,hc⟩ := separation F.a G.a h.1 h.2.1 h.2.2
  let m := max F.m G.m
  refine ⟨max A B*C^m,k*m,
    one_le_mul_of_one_le_of_one_le (hA.trans (le_max_left ..)) (one_le_pow₀ hC),?_⟩
  intro x u v N hf hg hN he σ
  let T := C*(N:ℝ)^k
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (Nat.one_le_cast.mpr hN))
  have hm : max ‖σ x‖ 1 ≤ max A B*T^m := by
    rcases hc hN he σ with h₁|h₂
    · exact (ha σ hf ht h₁).trans (mul_le_mul (le_max_left ..)
        (pow_le_pow_right₀ ht (le_max_left ..)) (by positivity) (by positivity))
    exact (hb σ hg ht h₂).trans (mul_le_mul (le_max_right ..)
      (pow_le_pow_right₀ ht (le_max_right ..)) (by positivity) (by positivity))
  simpa only [T,mul_pow,pow_mul,mul_assoc] using hm

theorem Apart.height {F G : Fiber} (h : Apart F G) (H : Fiber)
    (hi : ∀ i, IsIntegral ℤ (H.a i)) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x : K)
      {y u v : ℂ} {N : ℕ}, H.On x y → relatedJ x y →
      F.On x u → G.On x v → 0 < N → Correspondence N u v →
        absoluteHeight x ≤ C+Real.log ((N:ℝ)^k) := by
  obtain ⟨D,hD,hd⟩ := H.denominator hi
  obtain ⟨A,k,hA,ha⟩ := h.bound
  have hL : 1 ≤ (D:ℝ)*A := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hD) hA
  refine ⟨Real.log ((D:ℝ)*A),k,Real.log_nonneg hL,?_⟩
  intro K _ x y u v N hxy hr hf hg hN he
  have hn : 1 ≤ (N:ℝ)^k := one_le_pow₀ (Nat.one_le_cast.mpr hN)
  apply DiscPart.height_scaled K x D (by exact_mod_cast hD.ne') ((integralClosure ℤ ℂ).natCast_mem D) (hd hxy hr)
    (add_nonneg (Real.log_nonneg hL) (Real.log_nonneg hn))
  intro σ
  rw [map_natCast,Complex.norm_natCast,Real.exp_add,Real.exp_log (by positivity),Real.exp_log (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha hf hg hN he σ) (by positivity)

end
end ZilberPink.Legendre.CM.PoleLimits
