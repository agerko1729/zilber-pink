import ZilberPink.SeparatedSpectrumUniversal

/-!
# The ordinary spectra on algebraic samples control the entire coefficient model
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

theorem near_reading (W : Slots d l → Ring h) (hi : Injective (u ∘ s))
    (he : Finset.univ.image (u ∘ s) = P) (γ : Path x x) :
    ∀ᶠ t in 𝓝 u, reading W γ t ∈ spectrumAt (Finset.univ.image (t ∘ s)) x.val (coeff W t) := by
  have hc : ContinuousAt (fun t : Vec h => t ∘ s) u := (continuous_pi fun _ => continuous_apply _).continuousAt
  filter_upwards [hc.eventually (ScottMotion.slide_loops hi he x {γ} (finite_singleton _))] with t hv
  obtain ⟨y,e,_,_,hy,hγ⟩ := hv
  have hh : returnMatrix (coeff W t) (e.onPath γ) 1 = returnMatrix (coeff W t) γ 1 :=
    congrFun (framedReturn_eq_of_path (hγ γ (mem_singleton _)) (uncurry (coeff W)) (fun _ => 1)) t
  exact ⟨y,e.onPath γ,hy.symm,congrArg trace hh⟩

variable (M : SpectrumModel u s x.val)

theorem model_approach (t : M.T.M.Points) {U : Set (Vec h)} (hU : U ∈ 𝓝 (M.tuple t)) :
    ∃ y : M.T.M.Points, M.tuple y ∈ U ∧ ∀ i, IsAlgebraic ℚ (M.tuple y i) := by
  let p := M.T.M.value t
  let q := fun a : Vec M.T.n => a ∘ M.i
  have hq : Continuous q := continuous_pi fun i => continuous_apply _
  obtain ⟨y,_,hy,hu,ha⟩ := M.hT.exists_algebraicPoint_in_chart M.T.M.definedOverAlgebraics_univ
    (mem_univ p) (M.hj p) (hq.continuousAt hU)
  exact ⟨M.T.M.point y,hu,fun i => M.hT.chart_algebraic ha hy (M.i i)⟩

variable (hi : Injective (u ∘ s)) (he : Finset.univ.image (u ∘ s) = P)
    (hd : scalarPart (basis W u) = polePolynomial P)
include hi he hd

theorem model_denominator (t : M.T.M.Points) :
    scalarPart (basis W (M.tuple t)) = polePolynomial (M.sites t) :=
  specializes_denominator_base (hd.trans (congrArg polePolynomial he.symm)) hi (M.good _).1 (M.specializes t)

theorem model_spectrum (h : IntegralSpectra P (coeff W u)) (t : M.T.M.Points) :
    M.values (coeff W) t = spectrumAt P x.val (coeff W u) := by
  have hB (t : M.T.M.Points) (z : ℂ) (hz : z ∉ M.sites t) :
      AnalyticAt ℂ (uncurry (coeff W)) (M.tuple t,z) := by
    have ha : AnalyticAt ℂ (basis W) (M.tuple t) := by
      apply analyticAt_pi_iff.mpr
      intro i
      change AnalyticAt ℂ (fun y => MvPolynomial.eval₂ _ y (W i)) _
      simp only [MvPolynomial.eval₂_eq_eval_map]
      exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (show AnalyticAt ℂ id (M.tuple t) from analyticAt_id)) _
    exact (analytic_system (model_denominator M hi he hd t) hz).comp_of_eq
      ((ha.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  have ha : AnalyticOnNhd ℂ (coeff W u) (punctured P) :=
    fun _ hz => (analytic_system hd hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hh := (localTest_of_integral (x:=x) h hi he).spectrum_near hi he hd
  have ht : Tendsto M.tuple (𝓝 (M.T.M.point M.b)) (𝓝 u) := by
    simpa only [M.tuple_at] using M.continuous_tuple.tendsto (M.T.M.point M.b)
  exact M.propagate (spectrumAt_countable ha x) hB ((ht.eventually hh).mono fun z hz => hz (M.specializes z)) t

theorem model_subset {K : Set ℂ} (hK : IsClosed K)
    (h : ∀ t, (∀ i, IsAlgebraic ℚ (M.tuple t i)) → M.values (coeff W) t ⊆ K) (t : M.T.M.Points) :
    M.values (coeff W) t ⊆ K := by
  rintro a ⟨y,γ,hy,rfl⟩
  change reading W γ (M.tuple t) ∈ K
  by_contra hn
  have ht := (analytic_reading (model_denominator M hi he hd t) γ).continuousAt.eventually (hK.isOpen_compl.mem_nhds hn)
  have hr := near_reading (s:=s) (u:=M.tuple t) W (M.good _).1 rfl γ
  obtain ⟨v,⟨hv,he⟩,ha⟩ := model_approach M t (ht.and hr)
  rw [hy] at he
  exact hv (h v ha he)

theorem model_omission {K : Set ℂ} (hK : IsClosed K)
    (h : ∀ t, (∀ i, IsAlgebraic ℚ (M.tuple t i)) → M.values (coeff W) t ⊆ K)
    (hn : ∀ γ : Path x x, ¬ FillsDisk K (reading W γ u)) : LocalTest W x u := by
  obtain ⟨S,hS⟩ := exists_detectsTraces x r
  refine ⟨S,hS,fun γ _ => ⟨K,hK,hn γ,?_⟩⟩
  filter_upwards [near_reading W hi he γ] with t ht hs
  obtain ⟨σ,hσ⟩ := conjugate_separated hs
  have hv := model_subset M hi he hd hK h (M.T.M.point (M.hT.act σ M.b))
  rw [SpectrumModel.values,SpectrumModel.sites,M.tuple_act,hσ] at hv
  exact hv ht

end
end ZilberPink.ScottMotion.SeparatedSpectrum
