import ZilberPink.GramRadiusGate
import ZilberPink.GramVolumeBound
import ZilberPink.CauchyGateNorm

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak MeasureTheory RiemannCover PathCover CauchyGate FrameTaylor
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {w : punctured P} {A : Disk} {K : Set ℂ}

/-- Short continuations remove the growth with truncation
length, even without accurate inverse words. -/
theorem short_gate (hK : IsCompact K) (hP : K ⊆ punctured P) (ha : A.region ⊆ punctured P) (hw : A.center = w.val) :
    ∃ (δ : ℝ) (m : ℕ) (L : ℝ), 0 < δ ∧ 0 < m ∧ 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (F : ArithmeticFrame.Frame D h),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.layer w) (X : Frame (Fin r)),
        H.value x.val = metric X → ∀ (j : ℕ) (c : ℝ), 0 ≤ c → Control H A j c →
        ∀ s t : List (Step M (Fin r)), (∀ i ∈ s, i.ideal ∈ range ρ ∧ i.short K δ) →
          (∀ i ∈ t, i.ideal ∈ range ρ ∧ i.short K δ) → ∀ d,
          let U := gate (product F ρ d (m*d) s) (product F ρ d (m*d) t)
          let Z := double (copies d X)
          leak U⁻¹ Z Z = leak U Z Z ∧
            leak U Z Z ≤ 2*d*(r*(1+(max s.length t.length:ℕ))*B + cost M.S.degree j r L (H.total (flat D).base) c) := by
  obtain ⟨δ,m,hδ,hm,H⟩ := uniform_products hK hP
  obtain ⟨L,hL,hg⟩ := gate_bound ha hw
  refine ⟨δ,m,L,hδ,hm,hL,fun n M _ G _ _ D h F => ?_⟩
  obtain ⟨C,hC,h₀⟩ := H n M G D h F
  have h₁ := Real.log_nonneg hC
  let B := Real.log 8+3*Real.log C+Real.log 2/2
  have hB : 0 ≤ B := by unfold B;positivity
  refine ⟨B,hB,fun r ρ H hi x X hx j c hc hδ s t hs ht d => ?_⟩
  let k := max s.length t.length
  let U := gate (product F ρ d (m*d) s) (product F ρ d (m*d) t)
  have hU : ‖U‖ ≤ 8*C^(k*3) := by
    rw [pow_mul]
    exact (norm_gate (one_le_pow₀ hC)
      ((h₀ (Fin r) ρ s (fun a ha => (hs a ha).2) d).bound_le.trans (pow_le_pow_right₀ hC (le_max_left ..)))
      ((h₀ (Fin r) ρ t (fun a ha => (ht a ha).2) d).bound_le.trans (pow_le_pow_right₀ hC (le_max_right ..)))).1
  have hp := GramVolume.ordinary_growth U (by norm_num) hC hU
  simp only [Modes,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp
  have h₂ : 0 ≤ 2*(d:ℝ)*r*((k:ℝ)*(Real.log 8+Real.log 2/2)+3*Real.log C) := by positivity
  have hq := hg n M G D h F r ρ H hi x X hx j c hc hδ s t (fun i hi => (hs i hi).1) (fun i hi => (ht i hi).1) d (m*d)
  refine ⟨hq.1,?_⟩
  have hh := (abs_le.mp hq.2).2
  dsimp only [B,k,U] at hp h₂ ⊢
  linarith only [hh,hp,h₂]

end
end ZilberPink.GramRadius
