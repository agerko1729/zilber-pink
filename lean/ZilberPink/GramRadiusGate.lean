import ZilberPink.GramRadiusInvariant
import ZilberPink.GramVolumeAccuracy

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak GramVolume MeasureTheory RiemannCover PathCover CauchyGate
variable {P : Finset ℂ} {w : punctured P} {D₀ : Disk}

theorem gate_bound (hD : D₀.region ⊆ punctured P) (hw : D₀.center = w.val) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.layer w) (X : Frame (Fin r)),
        H.value x.val = metric X → ∀ (j : ℕ) (c : ℝ), 0 ≤ c → Control H D₀ j c →
        ∀ s t : List (Step M (Fin r)), (∀ i ∈ s, i.ideal ∈ range ρ) → (∀ i ∈ t, i.ideal ∈ range ρ) → ∀ d l,
          let U := gate (product A ρ d l s) (product A ρ d l t)
          let Z := double (copies d X)
          leak U⁻¹ Z Z = leak U Z Z ∧
            |leak U Z Z - logVol U| ≤ 2*d*cost M.S.degree j r L (H.total (flat D).base) c := by
  obtain ⟨L,hL,h⟩ := exists_invariant hD hw
  refine ⟨L,hL,fun n M _ G _ _ D k A r ρ H hi x X hx j c hc hk s t hs ht d l => ?_⟩
  obtain ⟨F,hF,hb⟩ := h n M G D r ρ H hi x X hx j c hc hk
  have hd (i : Step M (Fin r)) (hi : i.ideal ∈ range ρ) : Commute (i.ideal⁻¹.permMatrix ℂ) (gram F) := by
    obtain ⟨g,hg⟩ := hi
    rw [← hg]
    exact hF g
  let U := gate (product A ρ d l s) (product A ρ d l t)
  let V := double (copies d F)
  let Z := double (copies d X)
  have he : leak U V V = logVol U :=
    (parallel_gate A ρ d l F hF s t (fun i hi => hd i (hs i hi)) (fun i hi => hd i (ht i hi))).2
  have ha := change_frame U V Z V Z
  have hu := change_frame U Z V Z V
  rw [he,identity_double,identity_double] at ha hu
  have hm := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(d:ℝ))
  refine ⟨leak_inv _ _ (det_gate ..),?_⟩
  change |leak U Z Z - logVol U| ≤ _
  exact abs_le.mpr ⟨by linarith only [ha,hm],by linarith only [hu,hm]⟩

end
end ZilberPink.GramRadius
