import ZilberPink.SeparatedSpectrumSlides

/-!
# Nearby separated readings suffice for the integrality of every conjugate return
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

theorem LocalTest.integral (ht : LocalTest W x u) (hx : IsAlgebraic ℚ x.val)
    (hi : Injective (u ∘ s)) (he : Finset.univ.image (u ∘ s) = P)
    (hd : scalarPart (basis W u) = polePolynomial P)
    (hn : NormalSplit P (coeff W u) d) (R : Realization V (coeff W u)) :
    IntegralSpectra P (coeff W u) := by
  let p := pack u (initial x R)
  have hu : base h r p = u := base_pack _ _
  have hp : BasedPresentation W (fun b => b ∘ s) V x p := by
    constructor <;> rw [hu]
    · exact he
    · exact hi
    · exact hd
    · exact hn
    exact ⟨R,(matrix_pack _ _).symm⟩
  have ha := ht.spectrum_near hi he hd
  rw [← hu] at ha
  have hs : ∀ᶠ t in 𝓝 p, Specialization.Specializes p t →
      spectrumAt (Finset.univ.image (base h r t ∘ s)) x.val (coeff W (base h r t)) =
        spectrumAt P x.val (coeff W (base h r p)) := by
    filter_upwards [(analytic_base h r p).continuousAt.eventually ha] with t h hs
    exact h (specializes_base hs)
  intro σ y
  have hv : x.val ∉ P.image σ := by
    rintro hh
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hh
    exact x.property (σ.injective (he.trans (σ.fix hx).symm) ▸ hz)
  have hk := spectrum_orbit_of_near hp hs hx σ
  rw [hu] at hk
  rw [spectrumAt_change (analytic_image hn σ) y ⟨x.val,hv⟩,hk,← bettiSpectrum_eq (x:=x) R]
  exact bettiSpectrum_integral V x

theorem real_near_of_integral (ht : IntegralSpectra P (coeff W u))
    (hi : Injective (u ∘ s)) (he : Finset.univ.image (u ∘ s) = P) (γ : Path x x) :
    ∀ᶠ t in 𝓝 u, Separation.SeparatedOn (parameterClosure u) t → (reading W γ t).im = 0 := by
  have hc : ContinuousAt (fun t : Vec h => t ∘ s) u := (continuous_pi fun i => continuous_apply _).continuousAt
  filter_upwards [hc.eventually (ScottMotion.slide_loops hi he x {γ} (finite_singleton _))] with t hv hy
  obtain ⟨σ,hσ⟩ := conjugate_separated hy
  have hP : Finset.univ.image (t ∘ s) = P.image σ := by
    rw [← hσ,Function.comp_assoc,← Finset.image_image,he]
  rw [hP] at hv
  obtain ⟨y,e,_,_,_,hf⟩ := hv
  have hh : returnMatrix (coeff W t) (e.onPath γ) 1 = returnMatrix (coeff W t) γ 1 :=
    congrFun (framedReturn_eq_of_path (hf γ (mem_singleton _)) (uncurry (coeff W)) (fun _ => 1)) t
  have hR : reading W γ t ∈ spectrumAt (P.image σ) y.val (conjugate σ (coeff W u)) := by
    rw [← coeff_act,hσ]
    exact ⟨y,e.onPath γ,rfl,congrArg trace hh⟩
  obtain ⟨n,hn⟩ := ht σ y hR
  rw [← hn]
  exact Complex.intCast_im n

theorem localTest_of_integral (ht : IntegralSpectra P (coeff W u))
    (hi : Injective (u ∘ s)) (he : Finset.univ.image (u ∘ s) = P) : LocalTest W x u := by
  obtain ⟨S,hs⟩ := exists_detectsTraces x r
  exact ⟨S,hs,fun γ _ => .of_real (real_near_of_integral ht hi he γ)⟩

end
end ZilberPink.ScottMotion.SeparatedSpectrum
