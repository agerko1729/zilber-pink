import ZilberPink.CauchyGateLimits
import ZilberPink.CauchyGateNorm
import ZilberPink.CauchyGateCompactGrowth

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor ArithmeticFrame
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {K : Set ℂ}

/-- A bound on a single step gives the indicated logarithmic growth
for both directions of every gate. -/
theorem TransportGrowth.log_bound {R : ℝ} (H : TransportGrowth P K R) (hR : 1 ≤ R) :
    ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
      (D : Deck M G) (h : M.IsArithmetic) (A : Frame D h),
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
      (s t : List (Step M I)), (∀ a ∈ s, a.centers K) → (∀ a ∈ t, a.centers K) →
      ∀ k, s.length ≤ k → t.length ≤ k → ∀ d l,
      let U := gate (product A ρ d l s) (product A ρ d l t)
      let L := Real.log 8 + 3*(k:ℝ)*(E + (4*(d:ℝ)+2*(l:ℝ))*Real.log R)
      |Real.log ‖U‖| ≤ L ∧ |Real.log ‖U⁻¹‖| ≤ L := by
  intro n M _ G _ _ D h A
  obtain ⟨B,hB,hA⟩ := H n M G D h A
  refine ⟨Real.log B,Real.log_nonneg hB,fun I _ _ ρ s t hs ht k hsk htk d l => ?_⟩
  let F := B*R^(4*d+2*l)
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hR)
  have hp (v : List (Step M I)) (hv : ∀ a ∈ v, a.centers K) (hk : v.length ≤ k) :
      ‖product A ρ d l v‖ ≤ F^k := by
    refine le_trans (norm_list hF v ?_) (pow_le_pow_right₀ hF hk)
    intro a ha
    rcases a with e | ⟨x,y,γ⟩
    · exact (Matrix.permMatrix_l2_opNorm_le _).trans hF
    · exact hA I ρ x y (hv _ ha).1 (hv _ ha).2 d l
  have hg := norm_gate (one_le_pow₀ hF) (hp s hs hsk) (hp t ht htk)
  have ha : 1 ≤ 8*(F^k)^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ hF))
  have he : Real.log (8*(F^k)^3) = Real.log 8 + 3*(k:ℝ)*(Real.log B + (4*(d:ℝ)+2*(l:ℝ))*Real.log R) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    unfold F
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    ring
  dsimp only
  rw [← he]
  apply abs_log_le (Real.log_nonneg ha) (Matrix.mul_nonsing_inv _ (by simp))
  · rw [Real.exp_log (zero_lt_one.trans_le ha)]
    exact hg.1
  · rw [Real.exp_log (zero_lt_one.trans_le ha)]
    exact hg.2

/-- Uniform logarithmic growth even for distant continuations. The
slope depends only on the compact set of parameters and the punctures.
The intercept can depend on the arithmetic frame. -/
theorem uniform_log_growth (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : Deck M G) (h : M.IsArithmetic) (A : Frame D h),
      ∃ E : ℝ, 0 ≤ E ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s t : List (Step M I)), (∀ a ∈ s, a.centers K) → (∀ a ∈ t, a.centers K) →
        ∀ k, s.length ≤ k → t.length ≤ k → ∀ d l,
        let U := gate (product A ρ d l s) (product A ρ d l t)
        let L := Real.log 8 + 3*(k:ℝ)*(E + (4*(d:ℝ)+2*(l:ℝ))*C)
        |Real.log ‖U‖| ≤ L ∧ |Real.log ‖U⁻¹‖| ≤ L := by
  obtain ⟨R,hR,H⟩ := uniform_growth hK hP
  exact ⟨Real.log R,Real.log_nonneg hR,TransportGrowth.log_bound H hR⟩

end
end ZilberPink.CauchyGate
