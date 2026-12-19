import ZilberPink.GramVolumeDegree
import ZilberPink.GramVolumeAccuracy

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian GramField GramLeak MeasureTheory RiemannCover PathCover CauchyGate
variable {P : Finset ℂ} {w : punctured P}

/-- The cost of changing from ordinary to prescribed ellipsoids
is independent of the length and the accuracy of the gate. -/
theorem degree_accuracy {V : Set (Total w)} (hV : V ∈ 𝓝 (PathCover.point w)) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.layer w) (X : Frame (Fin r)),
        (∀ z ∈ V, H.value (transport M.S.cover x z) = metric X) →
        ∀ s t : List (Step M (Fin r)), (∀ i ∈ s, i.ideal ∈ range ρ) → (∀ i ∈ t, i.ideal ∈ range ρ) → ∀ d l,
          let U := gate (product A ρ d l s) (product A ρ d l t)
          let Z := double (copies d X)
          leak U⁻¹ Z Z = leak U Z Z ∧
            |leak U Z Z - logVol U| ≤ 2*d*((1+M.S.degree)*r*Real.log 2/2 +
              (M.S.degree:ℝ)^2*L*Real.sqrt (r*H.total (flat D).base)) := by
  obtain ⟨L,hL,h⟩ := degree_overhead hV
  refine ⟨L,hL,fun n M _ G _ _ D k A r ρ H hi x X hx s t hs ht d l => ?_⟩
  letI := Fintype.ofFinite G
  exact ⟨leak_inv _ _ (det_gate ..),(gate_accuracy A ρ X s t hs ht d l).trans
    (mul_le_mul_of_nonneg_left (h n M G D r ρ H hi x X hx) (by positivity))⟩

end
end ZilberPink.GramVolume
