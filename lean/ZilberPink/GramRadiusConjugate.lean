import ZilberPink.GramRadiusGate
import ZilberPink.FrameConjugateGates

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak MeasureTheory RiemannCover PathCover CauchyGate
variable {Q : Finset ℂ} {w : punctured Q} {A : Disk}

/-- At a conjugate place use the metric furnished on that cover.
No topology or metric is pushed through the field automorphism. -/
theorem conjugate_gate (ha : A.region ⊆ punctured Q) (hw : A.center = w.val) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (P : Finset ℂ) (n : ℕ) (M : Model P n) (N : Model Q n) [ConnectedSpace N.Ω]
        (σ : ℂ ≃+* ℂ) (u : M.Conjugate σ N) (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (F : ArithmeticFrame.Frame D h)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat (FrameConjugate.deck u D)) (rep ρ)),
      IntegrableOn H.baseDensity (punctured Q) → ∀ (x : N.layer w) (X : Frame (Fin r)),
        H.value x.val = metric X → ∀ (j : ℕ) (c : ℝ), 0 ≤ c → Control H A j c →
        ∀ s t : List (Step M (Fin r)),
          (∀ i ∈ s, i.ideal ∈ range ρ ∧ i.centers {a | IsAlgebraic ℚ a}) →
          (∀ i ∈ t, i.ideal ∈ range ρ ∧ i.centers {a | IsAlgebraic ℚ a}) → ∀ d l,
          let U := gate (product F ρ d l s) (product F ρ d l t)
          let Z := double (copies d X)
          leak (U⁻¹.map σ.toRingHom) Z Z = leak (U.map σ.toRingHom) Z Z ∧
            |leak (U.map σ.toRingHom) Z Z - logVol (U.map σ.toRingHom)| ≤
              2*d*cost N.S.degree j r L (H.total (punctured Q)) c := by
  obtain ⟨L,hL,h⟩ := gate_bound ha hw
  refine ⟨L,hL,fun P n M N _ σ u G _ _ D q F r ρ H hi x X hx j c hc hδ s t hs ht d l => ?_⟩
  have hp (v : List (Step M (Fin r))) (hv : ∀ i ∈ v, i.ideal ∈ range ρ ∧ i.centers {a | IsAlgebraic ℚ a}) :
      ∀ i ∈ v.map (FrameConjugate.step u), i.ideal ∈ range ρ := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    rw [FrameConjugate.ideal]
    exact (hv a ha).1
  have hb := h n N G (FrameConjugate.deck u D) (FrameConjugate.arithmetic u q) (FrameConjugate.frame u F)
    r ρ H hi x X hx j c hc hδ _ _ (hp s hs) (hp t ht) d l
  obtain ⟨he,he'⟩ := FrameConjugate.gates u F ρ d l s t (fun i hi => (hs i hi).2) (fun i hi => (ht i hi).2)
  dsimp only at hb
  rwa [he',he] at hb

end
end ZilberPink.GramRadius
