import ZilberPink.GramFieldOrbit

namespace ZilberPink.GramField

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian RiemannCover GramLeak FrameTaylor MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- An independent estimate from the ordinary Hermitian Dirichlet
integral on the punctured plane. The energy coefficient can depend on
the covering and both fixed open neighborhoods. -/
theorem energy_transport {P : Finset ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h),
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ (x y : M.Ω), (M.π x).val ∈ K → (M.π y).val ∈ K →
        ∀ V ∈ 𝓝 x, ∀ W ∈ 𝓝 y, ∃ L : ℝ, 0 ≤ L ∧
        ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
          IntegrableOn H.baseDensity (flat D).base → ∀ X Y : Frame (Fin r),
          (∀ z ∈ V, H.value z = metric X) → (∀ z ∈ W, H.value z = metric Y) →
          ∀ d l, leak (A.cauchyTransport ρ x y d l) (copies d X) (copies d Y) ≤
            ((d:ℝ)*r) * (L*Real.sqrt (H.total (flat D).base) + B + (4*(d:ℝ)+2*(l:ℝ))*C) := by
  obtain ⟨C,hC,ht⟩ := uniform_transport hK hP
  refine ⟨C,hC,fun n M _ G _ _ D h A => ?_⟩
  obtain ⟨B,hB,hg⟩ := ht n M G D h A
  refine ⟨B,hB,fun x y hx hy V hV W hW => ?_⟩
  obtain ⟨L,hL,hf⟩ := orbit_bound D hV hW
  refine ⟨L,hL,fun r ρ H hH X Y hv hw d l => ?_⟩
  have hh := hf r ρ H hH X Y hv hw
  simpa only [Modes,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using
    hg (Fin r) ρ x y hx hy X Y _ (mul_nonneg hL (Real.sqrt_nonneg _)) hh d l

end
end ZilberPink.GramField
