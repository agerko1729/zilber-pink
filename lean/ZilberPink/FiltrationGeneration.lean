import ZilberPink.FiltrationSections
import ZilberPink.FlagMatch

/-!
# Holomorphic generation of the Hodge filtration
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {d r : ℕ} {a : Fin r → ℤ} {H B : Vec d → Mat r}

/-- Every vector in the central step extends to a local holomorphic
section of that step. In the presence of constant ranks this tests
whether the steps are holomorphic subbundles. -/
def GeneratedSections (a : Fin r → ℤ) (H : Vec d → Mat r) : Prop :=
  ∀ p v, v ∈ step a (H 0) p →
    ∃ g : Vec d → Vec r, AnalyticAt ℂ g 0 ∧ g 0 = v ∧ ∀ᶠ t in 𝓝 0, g t ∈ step a (H t) p

theorem HorizontalFrame.generated (h : HorizontalFrame a H B) : GeneratedSections a H := by
  intro p v hv
  rw [← h.flags.self_of_nhds.2] at hv
  obtain ⟨u,hu,he⟩ := hv
  refine ⟨fun t => (B t).mulVec u,analyticAt_pi_iff.mpr fun i => ?_,he,?_⟩
  · change AnalyticAt ℂ (fun t => ∑ j, B t i j * u j) 0
    exact Finset.analyticAt_fun_sum _ fun j _ => (h.analytic i j).fun_mul analyticAt_const
  filter_upwards [h.flags] with t ht
  rw [← ht.2]
  exact ⟨u,hu,rfl⟩

theorem steps_of_columns {A C : Mat r} (hA : A.det ≠ 0) (hC : C.det ≠ 0)
    (hc : ∀ j, (fun i => C i j) ∈ step a A (a j)) : ∀ p, step a C p = step a A p := by
  suffices flagMatch a A C = 0 from fun p => ((flagMatch_eq_zero a hA hC).mp this p).symm
  funext ⟨i,j⟩
  by_cases h : a i < a j
  · have hh : (A⁻¹ * C) i j = 0 :=
      (mem_step_iff a A (isUnit_iff_ne_zero.mpr hA) _ _).mp (hc j) i (not_le.mpr h)
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_eq_zero,
      or_iff_right (inv_ne_zero hA)] at hh
    simpa only [flagMatch,if_pos h,Pi.zero_apply] using hh
  · simp only [flagMatch,if_neg h,Pi.zero_apply]
end
end ZilberPink.Coordinates
