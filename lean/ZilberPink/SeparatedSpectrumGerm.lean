import ZilberPink.MotionReturnTest
import ZilberPink.GaugeFamilyDensity
import ZilberPink.GaugeFamilySeparated

/-!
# Local scalar tests restricted to quantitatively separated conjugates
-/

namespace ZilberPink.ScottMotion.SeparatedSpectrum

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open Energy.Characters LogDegree ArithmeticKernel FrameTuple FreeCoordinates GaugeFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {P Q : Finset ℂ} {x : punctured P}
    {V : Variation (model P) r} {A : ℂ → Mat r}
    {d : Fin r → ℤ} {W : Slots d l → Ring h} {s : Fin l → Fin h} {u : Vec h}

theorem closure_conjugate (σ : ArithmeticAut) (u : Vec h) :
    parameterClosure (σ ∘ u) = parameterClosure u := by
  have hu : Specialization.Specializes u (σ ∘ u) := specializes_act σ u
  have hv := specializes_act σ.symm (σ ∘ u)
  rw [show σ.symm ∘ (σ ∘ u) = u from funext fun i => σ.symm_apply_apply _] at hv
  ext t
  rw [mem_parameterClosure,mem_parameterClosure]
  exact ⟨fun h p hp => h p (hu p hp),fun h p hp => h p (hv p hp)⟩

/-- The closure of the nearby separated values omits a disk
in the sense of `FillsDisk` at the central value. -/
def LocalOmission (u : Vec h) (f : Vec h → ℂ) : Prop :=
  ∃ K : Set ℂ, IsClosed K ∧ ¬ FillsDisk K (f u) ∧
    ∀ᶠ t in 𝓝 u, Separation.SeparatedOn (parameterClosure u) t → f t ∈ K

theorem LocalOmission.of_real {f : Vec h → ℂ}
    (hf : ∀ᶠ t in 𝓝 u, Separation.SeparatedOn (parameterClosure u) t → (f t).im = 0) :
    LocalOmission u f := by
  refine ⟨{z | z.im = 0},isClosed_eq Complex.continuous_im continuous_const,?_,hf⟩
  intro h
  apply h.uncountable_im
  apply (countable_singleton (0 : ℝ)).mono
  rintro _ ⟨z,hz,rfl⟩
  exact hz

theorem LocalOmission.constant {f : Vec h → ℂ} (hf : LocalOmission u f) (ha : AnalyticAt ℂ f u) :
    ∀ᶠ t in 𝓝 u, Specialization.Specializes u t → f t = f u := by
  obtain ⟨K,hK,hn,he⟩ := hf
  have h : ∀ᶠ v in 𝓝 u, (∃ σ : ArithmeticAut, σ ∘ u = v) → f v ∈ K := by
    filter_upwards [ha.eventually_analyticAt,eventually_eventually_nhds.mpr he] with v hv hh hσ
    obtain ⟨σ,e⟩ := hσ
    have ht := separated_parameter v
    rw [show parameterClosure v = parameterClosure u by rw [← e,closure_conjugate]] at ht
    by_contra! h₀
    obtain ⟨t,ht,h₁,h₂⟩ := (ht.and_eventually (hh.and (hv.continuousAt.eventually
      (hK.isOpen_compl.mem_nhds h₀)))).exists
    exact h₂ (h₁ ht)
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart u
  have hc : Tendsto C.g (𝓝 0) (𝓝 u) := by
    simpa only [C.center] using C.analytic.continuousAt.tendsto
  have hr : Tendsto (retract C) (𝓝 u) (𝓝 0) := by
    have he : retract C u = 0 := sub_self _
    exact he ▸ (retract_continuous C).tendsto u
  rcases LowerDimension.orbit_fills_disk C (ha.comp_of_eq C.analytic C.center) (hc.eventually h) with hg | hd
  · filter_upwards [hr.eventually hg,C.recover] with t ht hrec hs
    have he : C.g (retract C t) = t := hrec hs
    simpa only [Function.comp_apply,he,C.center] using ht
  exact (hn (show FillsDisk K (f u) by simpa only [FillsDisk,Function.comp_apply,C.center] using hd)).elim

end
end ZilberPink.ScottMotion.SeparatedSpectrum
