import ZilberPink.SeparatedSpectrumGerm
import ZilberPink.MotionNormalizedIntegral

/-!
# Detecting the unmarked spectrum from nearby separated coefficients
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

def reading (W : Slots d l → Ring h) (γ : Path x x) (u : Vec h) : ℂ :=
  (returnMatrix (coeff W u) γ 1).trace

def LocalTest (W : Slots d l → Ring h) (x : punctured P) (u : Vec h) : Prop :=
  ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S, LocalOmission u (reading W γ)

theorem analytic_reading (hd : scalarPart (basis W u) = polePolynomial P) (γ : Path x x) :
    AnalyticAt ℂ (reading W γ) u := by
  have ha : AnalyticAt ℂ (basis W) u := by
    apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun t => MvPolynomial.eval₂ _ t (W i)) u
    simp only [MvPolynomial.eval₂_eq_eval_map]
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (show AnalyticAt ℂ id u from analyticAt_id)) _
  have hh (z : ℂ) (hz : z ∉ P) : AnalyticAt ℂ (uncurry (coeff W)) (u,z) :=
    (analytic_system hd hz).comp_of_eq ((ha.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  have hr := analytic_framedReturn (A:=uncurry (coeff W)) (L:=fun _ => 1) γ
    (fun t => hh _ (γ t).property) analyticAt_const (by simp)
  exact ((traceLinearMap (Fin r) ℂ ℂ).toContinuousLinearMap.analyticAt _).comp hr

private theorem spectrum_slide {B : ℂ → Mat r} {y : punctured Q} {S : Set (Path x x)}
    (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured Q))
    (hs : DetectsTraces x r S) (e : Change ⟨P,x⟩ ⟨Q,y⟩)
    (he : ∀ γ ∈ S, ∀ t, (e.onPath γ t).val = (γ t).val)
    (ht : ∀ γ ∈ S, (returnMatrix B γ 1).trace = (returnMatrix A γ 1).trace) :
    spectrumAt Q y.val B = spectrumAt P x.val A := by
  let ρ := returnRep hb y (L:=1) (by simp)
  let τ := returnRep ha x (L:=1) (by simp)
  have hd : ∀ g, (ρ (e.loops g)).trace = (τ g).trace := by
    apply hs.2 (ρ.comp e.loops.toMonoidHom) τ
    intro γ hγ
    have hh : returnMatrix B (e.onPath γ) 1 = returnMatrix B γ 1 :=
      congrFun (framedReturn_eq_of_path (he γ hγ) (fun t : ℂ × ℂ => B t.2) (fun _ => 1)) 0
    change (ρ (e.loops (.fromPath (.mk γ)))).trace = (τ (.fromPath (.mk γ))).trace
    unfold ρ τ
    rw [e.loops_apply,returnRep_loop,returnRep_loop,hh]
    exact ht γ hγ
  rw [spectrumAt_eq_range y hb (L:=1) (by simp),spectrumAt_eq_range x ha (L:=1) (by simp)]
  apply Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    obtain ⟨t,rfl⟩ := e.loops.surjective g
    exact ⟨t,(hd t).symm⟩
  rintro _ ⟨g,rfl⟩
  exact ⟨e.loops g,hd g⟩

theorem LocalTest.spectrum_near (ht : LocalTest W x u)
    (hi : Injective (u ∘ s)) (he : Finset.univ.image (u ∘ s) = P)
    (hd : scalarPart (basis W u) = polePolynomial P) :
    ∀ᶠ t in 𝓝 u, Specialization.Specializes u t →
      spectrumAt (Finset.univ.image (t ∘ s)) x.val (coeff W t) = spectrumAt P x.val (coeff W u) := by
  obtain ⟨S,hs,hS⟩ := ht
  have hg : ∀ᶠ t in 𝓝 u, ∀ γ ∈ S, Specialization.Specializes u t → reading W γ t = reading W γ u :=
    (eventually_all_finite hs.1).mpr fun γ hγ => (hS γ hγ).constant (analytic_reading hd γ)
  have hc : ContinuousAt (fun t : Vec h => t ∘ s) u := (continuous_pi fun i => continuous_apply _).continuousAt
  have ha : AnalyticOnNhd ℂ (coeff W u) (punctured P) :=
    fun _ hz => (analytic_system hd hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  filter_upwards [hg,hc.eventually (ScottMotion.slide_loops hi he x S hs.1),
    hc.eventually (distinct_near hi)] with t hg hv hj hh
  obtain ⟨y,e,_,_,hy,he'⟩ := hv
  have hD := specializes_denominator_base (hd.trans (congrArg polePolynomial he.symm)) hi hj hh
  have hb : AnalyticOnNhd ℂ (coeff W t) (punctured (Finset.univ.image (t ∘ s))) :=
    fun _ hz => (analytic_system hD hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact (congrArg (fun w => spectrumAt _ w (coeff W t)) hy).trans
    (spectrum_slide ha hb hs e he' (fun γ hγ => hg γ hγ hh))

end
end ZilberPink.ScottMotion.SeparatedSpectrum
