import ZilberPink.SpectrumPullRatio
import ZilberPink.ADCRegular
import ZilberPink.PlaneVariationAtlas

/-!
# Every regular map of punctured lines is a rational substitution
-/

namespace ZilberPink.Fuchsian.LineSubstitution

open Function Coordinates Filter Set PathCover AffineLine PlaneVariation
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ} {f : Space P → Space Q}

private theorem meromorphic_line {g : ℂ → ℂ} {p : ℂ} (hg : MeromorphicAt g p)
    (he : ∀ᶠ z in 𝓝[≠] p, g z ∉ P) : (model P).MeromorphicCurveAt (line P ∘ g) p := by
  refine ⟨0,Eventually.of_forall fun _ => by simp,fun i => ?_⟩
  fin_cases i
  · simp
  apply hg.congr
  filter_upwards [he] with z hz
  simp [comp_apply,coord_line hz]

theorem exists_of_regular (hf : (model P).RegularInCharts (model Q) f) :
    ∃ e : LineSubstitution P Q, ∀ x, e.value (coord x) = coord (f x) := by
  let g := coord ∘ f ∘ line P
  have ha : ∀ z ∉ P, AnalyticAt ℂ g z := by
    intro z hz
    have hh := hf.holomorphicCurveAt (line_curve P z hz)
    have ht := analyticAt_pi_iff.mp (hh.analytic_chart (j:=0) (by simp)) 1
    simpa [g,comp_def] using ht
  have hm (k : ℂ → ℂ) (p : ℂ) (hk : MeromorphicAt k p) (he : ∀ᶠ z in 𝓝[≠] p, k z ∉ P) :
      MeromorphicAt (g ∘ k) p := by
    have h := (hf.meromorphicCurveAt (meromorphic_line hk he)).chart 0 1
    simpa [g,comp_def] using h
  obtain ⟨n,hn⟩ := rational_of_power_bounds ha
    (fun z _ => powerBoundAt_of_meromorphic (hm id z (MeromorphicAt.id z) (eventually_off P z)))
    (powerBoundInfinity_of_inv (powerBoundAt_of_meromorphic
      (hm _ 0 (MeromorphicAt.id 0).inv (eventually_off_inv P))))
  obtain ⟨a,hh⟩ := hn (ContinuousLinearMap.id ℂ ℂ)
  let b := polePolynomial P ^ n
  have hb (t : ℂ) : b.eval t = poles P t ^ n := by simp only [b,Polynomial.eval_pow,eval_polePolynomial]
  have hd (t : ℂ) (ht : t ∉ P) : b.eval t ≠ 0 := by rw [hb];exact pow_ne_zero _ ((poles_ne_zero _ _).mpr ht)
  have he (t : ℂ) (ht : t ∉ P) : a.eval t / b.eval t = coord (f (line P t)) := by
    rw [hb];exact (hh t ht).symm
  let e : LineSubstitution P Q := ⟨a,b,hd,fun t ht => by rw [he t ht];exact coord_notMem _⟩
  refine ⟨e,fun x => ?_⟩
  change a.eval (coord x) / b.eval (coord x) = _
  rw [he _ (coord_notMem x),line_coord]

end
end ZilberPink.Fuchsian.LineSubstitution
