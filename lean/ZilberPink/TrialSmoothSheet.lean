import ZilberPink.TrialSmoothPositive
import ZilberPink.DirichletCriterionSheets

/-!
# Averaging a flat metric in any sheet through a given point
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

theorem form_eq (L : Sheet X) {z : ℂ} (hz : z ∈ L.region) :
    H.value ∘ L.lift =ᶠ[𝓝 z] H.localForm (L.lift z) := by
  have ht := (L.cont _ hz).continuousAt (L.open_region.mem_nhds hz)
  filter_upwards [ht.eventually (H.agrees (L.lift z)),L.open_region.eventually_mem hz] with v hv h
  simpa only [Function.comp_apply,L.proj _ h] using hv

theorem sheet_smooth (L : Sheet X) {z : ℂ} (hz : z ∈ L.region) :
    ContDiffAt ℝ 1 (H.value ∘ L.lift) z := by
  have h := local_smooth H (L.lift z)
  rw [L.proj z hz] at h
  exact h.congr_of_eventuallyEq (form_eq H L hz)

def Good (X : FlatCover F Ω) (n : ℕ) (p : Ω) : Prop :=
  ∃ L : Sheet X, closedBall (X.z p) (radius n) ⊆ L.region ∧ L.lift (X.z p) = p

def mean (n : ℕ) (p : Ω) : Mat r := by
  classical
  exact if h : Good X n p then avg (H.value ∘ h.choose.lift) n (X.z p) else H.value p


theorem mean_eq {n : ℕ} {p : Ω} (L : Sheet X) (hL : closedBall (X.z p) (radius n) ⊆ L.region)
    (he : L.lift (X.z p) = p) : mean H n p = avg (H.value ∘ L.lift) n (X.z p) := by
  have h : Good X n p := ⟨L,hL,he⟩
  rw [mean,dif_pos h]
  have hu := h.choose.agree L (convex_closedBall _ _).isPreconnected h.choose_spec.1 hL
    (mem_closedBall_self (radius_pos n).le) (h.choose_spec.2.trans he.symm)
  exact avg_congr (fun _ hy => congrArg H.value (hu (ball_subset_closedBall hy)))

theorem mean_pos (n : ℕ) (p : Ω) : (mean H n p).PosDef := by
  by_cases h : Good X n p
  · obtain ⟨L,hL,he⟩ := h
    rw [mean_eq H L hL he]
    exact posDef (fun y hy => (sheet_smooth H L (hL hy)).continuousAt) (fun _ _ => H.pos _)
  rw [mean,dif_neg h]
  exact H.pos p

end
end ZilberPink.Energy.TrialSmooth
