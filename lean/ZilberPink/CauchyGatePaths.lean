import ZilberPink.CauchyGateSteps
import ZilberPink.CauchyGateEstimate
import ZilberPink.CauchyJetPaths

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor ArithmeticFrame
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {K : Set ℂ}

/-- A common truncation ratio and path radius work for every finite
register at every arithmetic level. In a product the constant grows
at most exponentially with the number of steps. -/
theorem uniform_products (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : Deck M G) (h : M.IsArithmetic) (A : Frame D h),
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s : List (Step M I)), (∀ a ∈ s, a.short K δ) → ∀ d,
        Approx ((1/2:ℝ)^d) (C^s.length) (register I d (permutation s)) (product A ρ d (m*d) s) := by
  obtain ⟨δ,m,hδ,hm,H⟩ := uniform_short_paths hK hP
  refine ⟨δ,m,hδ,hm,fun n M _ G _ _ D h A => ?_⟩
  obtain ⟨C,hC,hA⟩ := H n M G D h A
  refine ⟨1+C,le_add_of_nonneg_right hC,fun I _ _ ρ s hs d => ?_⟩
  rw [register_permutation,product]
  have ht : 0 ≤ (1/2:ℝ)^d := by positivity
  have hu : (1/2:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine Approx.list ht hu s fun a ha => ?_
  have hg : ‖register I d a.ideal‖ ≤ 1 := Matrix.permMatrix_l2_opNorm_le _
  refine ⟨ht,hu,le_add_of_nonneg_right hC,hg,?_⟩
  rcases a with e | ⟨x,y,γ⟩
  · simp only [Step.ideal,Step.actual,sub_self,norm_zero,add_sub_cancel_left]
    exact mul_nonneg hC ht
  · obtain ⟨hy,hγ⟩ := hs _ ha
    simpa only [Step.actual,Step.ideal,map_one,add_sub_cancel_left] using hA I ρ x y γ hy hγ d

def ideal {I : Type} [Fintype I] [DecidableEq I] (d : ℕ) (e : Equiv.Perm I) :
    Matrix (Modes I d ⊕ Modes I d) (Modes I d ⊕ Modes I d) ℂ :=
  Matrix.fromBlocks (register I d e) 0 0 (register I d e⁻¹)

theorem uniform_gates (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : Deck M G) (h : M.IsArithmetic) (A : Frame D h) (k : ℕ),
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s t : List (Step M I)), s.length ≤ k → t.length ≤ k →
        (∀ a ∈ s, a.short K δ) → (∀ a ∈ t, a.short K δ) → permutation t = (permutation s)⁻¹ →
        ∀ d, let U := gate (product A ρ d (m*d) s) (product A ρ d (m*d) t)
          Approx ((1/2:ℝ)^d) C (ideal d (permutation s)) U ∧
          Approx ((1/2:ℝ)^d) C (ideal d (permutation t)) U⁻¹ := by
  obtain ⟨δ,m,hδ,hm,H⟩ := uniform_products hK hP
  refine ⟨δ,m,hδ,hm,fun n M _ G _ _ D h A k => ?_⟩
  obtain ⟨C,hC,hA⟩ := H n M G D h A
  refine ⟨1+cost (C^k),le_add_of_nonneg_right (cost_nonneg (one_le_pow₀ hC)),
    fun I _ _ ρ s t hs ht hsk htk he d => ?_⟩
  have ha := (hA I ρ s hsk d).mono (pow_le_pow_right₀ hC hs)
  have hb := (hA I ρ t htk d).mono (pow_le_pow_right₀ hC ht)
  have h1 : register I d (permutation s) * register I d (permutation t) = 1 := by
    rw [← map_mul,he,mul_inv_cancel,map_one]
  have h2 : register I d (permutation t) * register I d (permutation s) = 1 := by
    rw [← map_mul,he,inv_mul_cancel,map_one]
  simpa only [ideal,he,inv_inv] using ha.doubled hb h1 h2

end
end ZilberPink.CauchyGate
