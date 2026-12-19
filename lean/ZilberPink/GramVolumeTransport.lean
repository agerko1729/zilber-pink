import ZilberPink.GramVolumeBound

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian RiemannCover GramField GramLeak FrameTaylor MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- The energy is divided by the register dimension. The constants
preceding it may depend on the regular cover and the two holes. -/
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
            ((d:ℝ)*r) * (L*Real.sqrt (H.total (flat D).base/r) + B + (4*(d:ℝ)+2*(l:ℝ))*C) := by
  obtain ⟨R,hR,ht⟩ := CauchyGate.uniform_growth hK hP
  refine ⟨Real.log R,Real.log_nonneg hR,fun n M _ G _ _ D h A => ?_⟩
  obtain ⟨B,hB,hg⟩ := ht n M G D h A
  letI := Fintype.ofFinite G
  have hb := Real.log_nonneg hB
  refine ⟨Real.log B + (2+Fintype.card G)*Real.log 2/2,by positivity,fun x y hx hy V hV W hW => ?_⟩
  obtain ⟨L,hL,hf⟩ := overhead_bound D hV hW
  refine ⟨L,hL,fun r ρ H hH X Y hv hw d l => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (hf r ρ H hH X Y hv hw) (Nat.cast_nonneg (α := ℝ) d)
  have hl := ordinary_growth _ hB hR (hg (Fin r) ρ x y hx hy d l)
  have he := bridge ρ X Y (fun Z hZ => (commute_transport A ρ x y d l Z hZ).eq)
  rw [max_self] at he
  simp only [Modes,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hl
  linarith only [hh,hl,he]

end
end ZilberPink.GramVolume
