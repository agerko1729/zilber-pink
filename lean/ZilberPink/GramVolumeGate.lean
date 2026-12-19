import ZilberPink.GramVolumeAccuracy
import ZilberPink.GramVolumeBound
import ZilberPink.GramFieldWords
import ZilberPink.CauchyGateGrowth

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian RiemannCover GramField GramLeak FrameTaylor MeasureTheory CauchyGate
open scoped Matrix.Norms.L2Operator

/-- The geometric coefficient of the square root of energy per
register dimension does not grow with the length of the words. -/
theorem energy_gate {P : Finset ℂ} {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : M.Ω) (V : Set M.Ω), V ∈ 𝓝 x → ∃ L : ℝ, 0 ≤ L ∧
        ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
          IntegrableOn H.baseDensity (flat D).base → ∀ X : Frame (Fin r), (∀ z ∈ V, H.value z = metric X) →
          ∀ s t : List (Step M (Fin r)), (∀ a ∈ s, admitted K ρ a) → (∀ a ∈ t, admitted K ρ a) → ∀ d l,
            let k := max s.length t.length
            let U := gate (product A ρ d l s) (product A ρ d l t)
            let Z := double (copies d X)
            leak U⁻¹ Z Z = leak U Z Z ∧
              leak U Z Z ≤ (2*(d:ℝ)*r) * (L*Real.sqrt (H.total (flat D).base/r) +
                (1+(k:ℝ))*B + 3*k*(4*(d:ℝ)+2*(l:ℝ))*C) := by
  obtain ⟨C,hC,hw⟩ := uniform_log_growth hK hP
  refine ⟨C,hC,fun n M _ G _ _ D h A => ?_⟩
  letI := Fintype.ofFinite G
  obtain ⟨E,hE,hS⟩ := hw n M G D h A
  let b := Real.log 8 + (2+Fintype.card G)*Real.log 2/2
  have hb : 0 ≤ b := by unfold b;positivity
  refine ⟨b + 3*E,by positivity,fun x V hV => ?_⟩
  obtain ⟨L,hL,h₀⟩ := overhead_bound D hV hV
  refine ⟨L,hL,fun r ρ H hH X hX s t hs ht d l => ?_⟩
  let k := max s.length t.length
  let U := gate (product A ρ d l s) (product A ρ d l t)
  let Z := double (copies d X)
  let v := Real.log 8 + 3*(k:ℝ)*(E + (4*(d:ℝ)+2*(l:ℝ))*C)
  have hv : 0 ≤ v := by unfold v;positivity
  have hu : |Real.log ‖U‖| ≤ v := (hS (Fin r) ρ s t (fun i hi => (hs i hi).1) (fun i hi => (ht i hi).1)
    k (le_max_left ..) (le_max_right ..) d l).1
  have ha : ‖U‖ ≤ Real.exp v := by
    rcases (norm_nonneg U).eq_or_lt with h | h
    · rw [← h];exact (Real.exp_pos _).le
    exact (Real.log_le_iff_le_exp h).mp ((le_abs_self _).trans hu)
  have hg := ordinary_bound U hv ha
  have he : leak U Z Z ≤ logVol U + 2*d*overhead ρ X X := by
    have hq := (abs_le.mp (gate_accuracy A ρ X s t (fun i hi => (hs i hi).2) (fun i hi => (ht i hi).2) d l)).2
    exact sub_le_iff_le_add'.mp hq
  have hh := mul_le_mul_of_nonneg_left (h₀ r ρ H hH X X hX hX) (by positivity : 0 ≤ 2*(d:ℝ))
  simp only [Modes,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul] at hg
  refine ⟨leak_inv _ _ (det_gate ..),?_⟩
  have h₁ : 0 ≤ (2*(d:ℝ)*r) * ((k:ℝ)*b+3*E) := by positivity
  dsimp only [k,v,U,Z,b] at hg he h₁ ⊢
  linarith only [he,hg,hh,h₁]

end
end ZilberPink.GramVolume
