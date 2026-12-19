import ZilberPink.FiltrationGeneration

/-!
# Equivalence between sectionwise transversality and horizontal frames
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {d r : ℕ} {a : Fin r → ℤ} {H : Vec d → Mat r}

/-- No holomorphicity of the pointwise Hodge decomposition is assumed.
Extending columns with their individual filtration degrees gives a
common holomorphic frame adapted to every step. -/
theorem horizontalFrame_iff_sections (hd : ∀ᶠ t in 𝓝 0, (H t).det ≠ 0) :
    (∃ B, HorizontalFrame a H B) ↔ GeneratedSections a H ∧ TransverseSections a H := by
  refine ⟨fun ⟨_,h⟩ => ⟨h.generated,h.sections⟩,fun ⟨hg,ht⟩ => ?_⟩
  choose g ha he hm using fun j => hg (a j) _ (column_mem_step a (H 0) j)
  let B : Vec d → Mat r := fun t i j => g j t i
  have hB : B 0 = H 0 := funext fun i => funext fun j => congrFun (he j) i
  have hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0 := fun i j => analyticAt_pi_iff.mp (ha j) i
  have hu : (B 0).det ≠ 0 := hB.symm ▸ hd.self_of_nhds
  refine ⟨B,hb,?_,?_⟩
  · filter_upwards [hd,(analytic_det_frame hb).continuousAt.eventually_ne hu,eventually_all.mpr hm]
      with t h₁ h₂ h₃
    exact ⟨h₂,steps_of_columns h₁ h₂ h₃⟩
  intro v j
  have hh : (fun i => tangent B v i j) = fderiv ℂ (g j) 0 v :=
    funext fun i => DFunLike.congr_fun (fderiv_apply (ha j).differentiableAt i) v
  rw [hB,hh]
  exact ht (a j) (g j) (ha j) (hm j) v
end
end ZilberPink.Coordinates
