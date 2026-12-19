import ZilberPink.TrialSmoothEquivariance
import ZilberPink.TrialSmoothLocal
import ZilberPink.DirichletBochnerBound

/-!
# The averaged metric is a single smooth convolution locally
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)

variable (L : Sheet X) {z : ℂ}

theorem mean_at_lift {n : ℕ} (hb : closedBall z (radius n) ⊆ L.region) :
    mean H n (L.lift z) = avg (H.value ∘ L.lift) n z := by
  have he := L.proj z (hb (mem_closedBall_self (radius_pos n).le))
  exact (mean_eq H L (he.symm ▸ hb) (congrArg L.lift he)).trans (congrArg _ he)

theorem eventual_mean (hz : z ∈ L.region) :
    ∃ g : ℂ → Mat r, HasCompactSupport g ∧ ContDiff ℝ 1 g ∧ H.value ∘ L.lift =ᶠ[𝓝 z] g ∧
      ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, mean H p.1 ∘ L.lift =ᶠ[𝓝 p.2] avg g p.1 := by
  obtain ⟨g,hc,hs,he⟩ := truncate (sheet_smooth H L hz)
  refine ⟨g,hc,hs,he,eventual_germs (P := fun p => mean H p.1 (L.lift p.2) = avg g p.1 p.2) ?_⟩
  filter_upwards [eventual_balls (inter_mem (L.open_region.mem_nhds hz) he)] with p hp
  exact (mean_at_lift H L (hp.trans inter_subset_left)).trans
    (avg_congr (fun _ h => (hp (ball_subset_closedBall h)).2))


theorem mean_smooth (hz : z ∈ L.region) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, Smooth (mean H p.1 ∘ L.lift) p.2 := by
  obtain ⟨g,_,hs,_,he⟩ := eventual_mean H L hz
  filter_upwards [he] with p hp
  have h : Smooth (avg g p.1) p.2 := .of_forall fun _ => (smooth g hs.continuous p.1).contDiffAt
  exact h.congr hp

theorem mean_limit (hz : z ∈ L.region) :
    Tendsto (fun p : ℕ × ℂ => mean H p.1 (L.lift p.2)) (atTop ×ˢ 𝓝 z) (𝓝 (H.value (L.lift z))) ∧
    Tendsto (fun p : ℕ × ℂ => fderiv ℝ (mean H p.1 ∘ L.lift) p.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (fderiv ℝ (H.value ∘ L.lift) z)) := by
  obtain ⟨g,hc,hs,hg,he⟩ := eventual_mean H L hz
  rw [show H.value (L.lift z) = g z from hg.eq_of_nhds,hg.fderiv_eq]
  exact ⟨(tendsto g hs.continuous z).congr' (he.mono fun _ h => h.eq_of_nhds.symm),
    (tendsto_deriv g hc hs z).congr' (he.mono fun _ h => h.fderiv_eq.symm)⟩

end
end ZilberPink.Energy.TrialSmooth
