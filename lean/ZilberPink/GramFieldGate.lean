import ZilberPink.GramFieldTransport
import ZilberPink.GramFieldWords

namespace ZilberPink.GramField

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian RiemannCover GramLeak FrameTaylor MeasureTheory CauchyGate
open scoped Matrix.Norms.L2Operator

/-- A single hole and its translates suffice. At fixed surface and
hole the coefficient of the square root of energy is independent of
the register, the metric and every center of a path step. -/
theorem energy_gate {P : Finset ℂ} {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : M.Ω) (V : Set M.Ω), V ∈ 𝓝 x → ∃ L : ℝ, 0 ≤ L ∧
        ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
          IntegrableOn H.baseDensity (flat D).base → ∀ X : Frame (Fin r), (∀ z ∈ V, H.value z = metric X) →
          ∀ s t : List (Step M (Fin r)), (∀ a ∈ s, admitted K ρ a) → (∀ a ∈ t, admitted K ρ a) → ∀ d l,
            let U := gate (product A ρ d l s) (product A ρ d l t)
            let Z := double (copies d X)
            leak U⁻¹ Z Z = leak U Z Z ∧
              leak U Z Z ≤ ((d:ℝ)*r) * (11*Real.log 3/2 +
                (2*s.length+t.length:ℕ)*(L*Real.sqrt (H.total (flat D).base) + B + (4*(d:ℝ)+2*(l:ℝ))*C)) := by
  obtain ⟨C,hC,hw⟩ := word_estimate hK hP
  refine ⟨C,hC,fun n M _ G _ _ D h A => ?_⟩
  obtain ⟨B,hB,hS⟩ := hw n M G D h A
  refine ⟨B,hB,fun x V hV => ?_⟩
  obtain ⟨L,hL,h₀⟩ := orbit_bound D hV hV
  refine ⟨L,hL,fun r ρ H hH X hX s t hs ht d l => ?_⟩
  let f := fun _ : ℕ => copies d X
  have he := cauchy_loops A ρ d l s t f f rfl rfl rfl
  refine ⟨he.1,?_⟩
  have ht' := hS (Fin r) ρ X _ (mul_nonneg hL (Real.sqrt_nonneg _)) (h₀ r ρ H hH X X hX hX)
  have ha := ht' s hs d l
  have hb := ht' t ht d l
  have hc := he.2
  simp only [f,slack,Modes,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at ha hb hc
  push_cast
  linarith only [ha,hb,hc]

end
end ZilberPink.GramField
