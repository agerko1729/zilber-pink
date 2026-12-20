import ZilberPink.SeparatedSpectrumPower
import ZilberPink.SeparatedSpectrumInterval
import ZilberPink.SeparatedSpectrumGerm

/-!
# A one-sided real test on separated specializations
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

open Separation
variable {f : Vec h → ℂ}

/-- In every sufficiently short initial interval, some positive
increments are missing on a set of positive outer measure. -/
def OneSided (u : Vec h) (f : Vec h → ℂ) : Prop :=
  ∃ K : Set ℝ, ¬ FillsInterval K ∧ ∀ᶠ t in 𝓝 u, SeparatedOn (parameterClosure u) t →
    ∀ b ∈ Ioo (0:ℝ) 1, f t - f u = (b:ℂ) → b ∈ K

theorem OneSided.of_countable {K : Set ℂ} (hK : K.Countable)
    (hf : ∀ᶠ t in 𝓝 u, SeparatedOn (parameterClosure u) t →
      ∀ b ∈ Ioo (0:ℝ) 1, f t - f u = (b:ℂ) → f t ∈ K) : OneSided u f := by
  let g := fun t : ℂ => (t - f u).re
  refine ⟨g '' K,fun h => h.uncountable (hK.image g),?_⟩
  filter_upwards [hf] with t ht hs b hb he
  exact ⟨f t,ht hs b hb he,by simp only [g,he,Complex.ofReal_re]⟩

theorem OneSided.constant (ht : OneSided u f) (hs : SeparatedOn (parameterClosure u) u)
    (ha : AnalyticAt ℂ f u) : ∀ᶠ t in 𝓝 u, Specialization.Specializes u t → f t = f u := by
  obtain ⟨K,hK,ht⟩ := ht
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart u
  have hc : ∀ᶠ t in 𝓝 0, (f ∘ C.g) t = (f ∘ C.g) 0 := by
    by_contra hn
    obtain ⟨m,p,hm,hp,h₀,he⟩ := ray_of_nonconstant (ha.comp_of_eq C.analytic C.center) hn
    let v := C.g ∘ p
    have hv : AnalyticAt ℂ v 0 := C.analytic.comp_of_eq hp h₀
    have hc : v 0 = u := by rw [show v 0 = C.g (p 0) from rfl,h₀,C.center]
    have h₁ : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [h₀] using hp.continuousAt.tendsto
    have h₂ : Tendsto v (𝓝 0) (𝓝 u) := by simpa only [hc] using hv.continuousAt.tendsto
    have hh : SeparatedOn (parameterClosure u) (v 0) := by rwa [hc]
    apply hK
    apply hh.power_fills_interval hv hm
    filter_upwards [he,h₁.eventually C.lands,h₂.eventually ht] with t he hl ht
    simp only [Function.comp_apply,C.center] at he
    exact ⟨mem_parameterClosure.mpr hl,fun h b hb e => ht h b hb (he.trans e)⟩
  have hr : Tendsto (retract C) (𝓝 u) (𝓝 0) := by
    have he : retract C u = 0 := sub_self _
    exact he ▸ (retract_continuous C).tendsto u
  filter_upwards [hr.eventually hc,C.recover] with t ht he hh
  have hrec : C.g (retract C t) = t := he hh
  simpa only [Function.comp_apply,hrec,C.center] using ht

theorem OneSided.omission (ht : OneSided u f) (hs : SeparatedOn (parameterClosure u) u)
    (ha : AnalyticAt ℂ f u) : LocalOmission u f := by
  refine ⟨{f u},isClosed_singleton,fun h => h.uncountable_im ((countable_singleton _).image Complex.im),?_⟩
  filter_upwards [ht.constant hs ha] with t ht he
  exact ht (mem_parameterClosure.mp he.1)

end
end ZilberPink.ScottMotion.SeparatedSpectrum
