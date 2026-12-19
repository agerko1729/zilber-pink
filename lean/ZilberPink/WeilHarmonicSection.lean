import ZilberPink.DirichletTension
import ZilberPink.ACBDisk
import ZilberPink.FASection
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Smooth splitting operators and horizontal sections

Every vector in a filtration step extends to a holomorphic section
whose derivative drops by at most one step.
-/

namespace ZilberPink.Coordinates.WeilHarmonic

open Matrix Filter Set Function Energy.Dirichlet PuncturedLine SplitAnalytic
open scoped Matrix.Norms.Frobenius Topology ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : ℂ → Mat r} {x : ℂ}

private def matrixOf : (Fin r → Fin r → ℂ) →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap { toFun := fun b => b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem smooth_of_entries (h : ∀ i j, AnalyticAt ℝ (fun z => B z i j) x) : Smooth B x := by
  have hb : AnalyticAt ℝ (fun z (i j : Fin r) => B z i j) x :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (h i)
  have ht : AnalyticAt ℝ B x := (matrixOf.analyticAt _).comp hb
  exact ht.eventually_analyticAt.mono fun _ ha => ha.contDiffAt

variable (h : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q B z)
include h

theorem smooth_op (s : ℤ → ℂ) : Smooth (fun z => op a (B z) s) x := by
  obtain ⟨_,F,hf⟩ := h.self_of_nhds
  have ht := (eventually_analytic_op a (fun i j => (hf.analytic i j).restrictScalars) hf.flags
    (((tendsto_center x).eventually h).mono fun _ ht => ht.1)).self_of_nhds
  refine smooth_of_entries fun i j => ?_
  have hh := (ht s i j).comp_of_eq ((analytic_offset x).restrictScalars (𝕜 := ℝ)) (offset_self x)
  simpa only [Function.comp_def,center_offset] using hh

theorem exists_section {p : ℤ} {v : Vec r} (hv : v ∈ step a (B x) p) :
    ∃ f : ℂ → Vec r, AnalyticAt ℂ f x ∧ f x = v ∧
      (∀ᶠ z in 𝓝 x, f z ∈ step a (B z) p) ∧ deriv f x ∈ step a (B x) (p-1) := by
  obtain ⟨F,hF,h₀,hnear⟩ := disk_frame h
  obtain ⟨f,hf,hv',he,hd⟩ := FixedPart.exists_section hF h₀ hnear (by simpa using hv)
  refine ⟨f ∘ offset x,hf.comp_of_eq (analytic_offset x) (offset_self x),by simpa,?_,?_⟩
  · filter_upwards [(tendsto_offset x).eventually he] with z hz
    simpa using hz.1
  let g := fun z : ℂ => f (z • (1 : Vec 1))
  have ht : f ∘ offset x = fun z => g (z-x) := by
    funext z
    exact congrArg f (by ext; simp [offset])
  rw [ht,deriv_comp_sub_const,sub_self]
  simpa only [zero_smul,h₀,Function.comp_apply,center_zero] using (hd 1).self_of_nhds

end
end ZilberPink.Coordinates.WeilHarmonic
