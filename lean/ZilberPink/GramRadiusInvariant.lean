import ZilberPink.GramRadiusAnchor
import ZilberPink.GramRadiusFiber
import ZilberPink.GramRadiusDensity

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak GramVolume MeasureTheory RiemannCover PathCover
variable {P : Finset ℂ} {w : punctured P} {D₀ : Disk}

/-- The scalar bound tracks the degree, number of radius
halvings, register dimension, Dirichlet integral and center error. -/
def cost (e j r : ℕ) (L E c : ℝ) :=
  r*(Real.log 2 + Real.log (1+e))/2 + e*((L+128*Real.sqrt (j+1))*Real.sqrt (r*E)+2*c)

theorem exists_invariant (hD : D₀.region ⊆ punctured P) (hw : D₀.center = w.val) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.layer w) (X : Frame (Fin r)),
        H.value x.val = metric X → ∀ (j : ℕ) (c : ℝ), 0 ≤ c → Control H D₀ j c →
          ∃ Z, Parallel ρ Z ∧ leak 1 Z X + leak 1 X Z ≤ cost M.S.degree j r L (H.total (flat D).base) c := by
  obtain ⟨L,hL,h⟩ := fiber_bound hD hw
  refine ⟨L,hL,fun n M _ G _ _ D r ρ H hi x X hX j c hc hδ => ?_⟩
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite (M.layer w)
  obtain ⟨Z,hZ,he,hu⟩ := exists_precision X D ρ H x hX
  refine ⟨Z,hZ,?_⟩
  have hv := h n M G D r ρ H hi x j c hc hδ
  rw [← he,hX] at hv
  rw [leak_metric X Z,Matrix.conjTranspose_one,one_mul,mul_one,add_comm (metric Z)]
  unfold cost
  linarith only [hu,hv]

end
end ZilberPink.GramRadius
