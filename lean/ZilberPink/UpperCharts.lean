import ZilberPink.UpperChartsTransition
import ZilberPink.FlatFlag

/-!
# A polarized integral variation from upper half-plane charts
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace UpperCharts

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (U : UpperCharts M) {i x : X} {d : ℕ} {f : Vec d → X}

theorem horizontal {H B : Vec d → Mat 2} (ha : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (hh : ∀ᶠ t in 𝓝 0, (H t).det ≠ 0 ∧ (B t).det ≠ 0 ∧ step label (B t) 1 = step label (H t) 1) :
    HorizontalFrame label H B := by
  refine ⟨ha,hh.mono fun t h => ⟨h.2.1,same_steps h.2.1 h.1 h.2.2⟩,fun v j => ?_⟩
  have ht : label j - 1 ≤ 0 := by fin_cases j <;> simp [label]
  rw [step_full hh.self_of_nhds.2.1 ht]
  exact mem_univ _

theorem horizontal_chart (hf : M.Plot f) (hi : f 0 ∈ U.patch i) :
    HorizontalFrame label (splitting ∘ U.value i ∘ f) (fun t => frame (U.value i (f t)) 0) := by
  apply horizontal
  · intro k l
    fin_cases k <;> fin_cases l
    · exact U.analytic i d f hf hi
    all_goals exact analyticAt_const
  filter_upwards [hf.eventually_of_near (U.openPatch i _ hi)] with t ht
  have hp := U.pos i (f t) ht
  refine ⟨(polarized hp).basis,?_,?_⟩
  · rw [det_frame,sub_zero]
    intro h
    simp only [h,Complex.zero_im,lt_self_iff_false] at hp
  ext v
  exact (step_one _ _ v).trans (step_one _ _ v).symm

def variation : Variation M 2 where
  weight := 1
  label := label
  patch := U.patch
  covers := U.covers
  openPatch := U.openPatch
  change := U.change
  id_change := U.id_change
  cocycle := U.cocycle
  locallyConstant := U.locallyConstant
  Q := fun _ => form
  H := fun i x => splitting (U.value i x)
  polarized := fun i x h => polarized (U.pos i x h)
  isometry := fun _ _ _ hi hj v w => U.isometry hi hj v w
  compatibility := fun _ _ _ hi hj p => U.compatibility hi hj p
  transversality := fun _ _ _ hf hi => ⟨_,U.horizontal_chart hf hi.self_of_nhds⟩

theorem step_variation (i x : X) (v : Vec 2) :
    v ∈ step U.variation.label (U.variation.H i x) 1 ↔ v 0 = U.value i x * v 1 :=
  step_one _ _ v

variable [IrreducibleSpace X]

theorem period_pos (hf : M.Plot f) (hi : f 0 ∈ U.patch i)
    (hn : ¬ ∀ᶠ t in 𝓝 0, U.value i (f t) = U.value i (f 0)) : 0 < U.variation.data.p (whole X) := by
  have hh : 0 ≤ U.variation.data.p (whole X) := Int.natCast_nonneg _
  by_contra hp
  have he := U.variation.eventually_step_eq_of_period_zero (le_antisymm (le_of_not_gt hp) hh) hf
    (.of_forall fun _ => mem_univ _) hi
  apply hn
  filter_upwards [he] with t ht
  let v : Vec 2 := ![U.value i (f t),1]
  have hv := (U.step_variation i (f t) v).mpr (by simp [v])
  rw [ht] at hv
  simpa [v] using (U.step_variation i (f 0) v).mp hv

end UpperCharts

end
end ZilberPink.Coordinates
