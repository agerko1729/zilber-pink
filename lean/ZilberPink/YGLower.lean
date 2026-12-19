import ZilberPink.YGWeakFlux
import ZilberPink.YDFlux

/-!
# The log-gradient density on a finite union of charts

The gradient field only needs to be measured on the region
used in the estimate. This avoids any countability assumption
on the whole covering space.
-/

namespace ZilberPink.Energy.PlaneAtlas

open MeasureTheory Set Filter Function

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {A : PlaneAtlas Ω} {μ ν : Measure Ω} {B : Set Ω} {e : Ω → ℝ}

def gradSqOn (A : PlaneAtlas Ω) (B : Set Ω) (e : Ω → ℝ) : Ω → ℝ :=
  B.indicator (fun x => ‖A.diff (Real.log ∘ e) x‖^2)

theorem gradSqOn_measurable (h : A.FinitelyCovered B) (hb : MeasurableSet B) :
    Measurable (A.gradSqOn B e) := by
  classical
  refine h.induction hb (P := fun S => Measurable (A.gradSqOn S e)) ?_ ?_ ?_
  · simp [gradSqOn]
  · intro i S _ hm hi
    let F := fun z => ‖fderiv ℝ ((Real.log ∘ e) ∘ (A.chart i).lift) z‖^2
    have hf : Measurable F := (measurable_fderiv ℝ _).norm.pow_const 2
    have he : A.gradSqOn S e = S.indicator (F ∘ A.proj) := by
      funext x
      by_cases hx : x ∈ S
      · simp only [gradSqOn,indicator_of_mem hx,comp_apply,diff_eq (A.chart i) (hi hx)]
        rfl
      · simp [gradSqOn,indicator_of_notMem hx]
    rw [he]
    exact (hf.comp A.cont.measurable).indicator hm
  · intro S T hs _ _ hf hg
    have he : A.gradSqOn (S ∪ T) e = S.piecewise (A.gradSqOn S e) (A.gradSqOn T e) := by
      funext x
      by_cases hx : x ∈ S
      · simp [gradSqOn,hx]
      · by_cases hy : x ∈ T <;> simp [gradSqOn,hx,hy]
    rw [he]
    exact hf.piecewise hs hg

private def density (A : PlaneAtlas Ω) (e : Ω → ℝ) (x : Ω) :=
  ENNReal.ofReal (flux (e x) * ‖A.diff (Real.log ∘ e) x‖^2)

private theorem lower_chart (ha : A.EuclideanArea μ) (he : A.Regular e) (hf : A.WeakFlux e ν)
    (hm : MeasurableSet B) {i : Ω} (hs : B ⊆ (A.chart i).region) :
    (∫⁻ x in B, A.density e x ∂μ) ≤ ν B := by
  let T := A.chart i
  let f := e ∘ T.lift
  let F := fun z => ENNReal.ofReal (Weak.density f z)
  have hfm := (he.continuous.comp T.cont).measurable
  have hF : Measurable F :=
    (((measurable_const.mul hfm).div ((measurable_const.add hfm).pow_const 3)).mul
      ((measurable_fderiv ℝ (Real.log ∘ f)).norm.pow_const 2)).ennreal_ofReal
  have hh : A.density e =ᵐ[μ.restrict B] F ∘ A.proj := by
    filter_upwards [ae_restrict_mem hm] with x hx
    unfold density F Weak.density f
    simp only [comp_apply,T.recover (hs hx),diff_eq T (hs hx)]
    rfl
  have hsub : A.proj '' B ⊆ T.domain := by rintro _ ⟨x,hx,rfl⟩; exact T.project (hs hx)
  calc
    _ = ∫⁻ x in B, F (A.proj x) ∂μ := lintegral_congr_ae hh
    _ = ∫⁻ z in A.proj '' B, F z := by rw [← lintegral_map hF A.cont.measurable,ha.map_restrict hm hs]
    _ = (Weak.weighted volume (Weak.density f)).restrict T.domain (A.proj '' B) := by
      rw [Measure.restrict_eq_self _ hsub,Weak.weighted,withDensity_apply _ (image_measurable hm hs)]
    _ ≤ A.localMeasure ν i (A.proj '' B) := hf.lower i _
    _ = ν B := (measure_eq_local hm hs).symm

theorem WeakFlux.lower_on (hf : A.WeakFlux e ν) (ha : A.EuclideanArea μ)
    (he : A.Regular e) (h : A.FinitelyCovered B) (hm : MeasurableSet B) :
    μ.withDensity (fun x => ENNReal.ofReal (flux (e x) * A.gradSqOn B e x)) ≤ ν := by
  classical
  have hh (K : Set Ω) (hk : MeasurableSet K) (hs : K ⊆ B) : (∫⁻ x in K, A.density e x ∂μ) ≤ ν K := by
    refine (h.mono hs).induction hk (P := fun S => (∫⁻ x in S, A.density e x ∂μ) ≤ ν S) (by simp)
      (fun _ _ _ hS ht => lower_chart ha he hf hS ht) ?_
    intro S T _ hT hd ihS ihT
    rw [lintegral_union hT hd,measure_union hd hT]
    exact add_le_add ihS ihT
  have hd : (fun x => ENNReal.ofReal (flux (e x) * A.gradSqOn B e x)) = B.indicator (A.density e) := by
    funext x
    by_cases hx : x ∈ B <;> simp [gradSqOn,density,hx]
  rw [hd,withDensity_indicator hm]
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [withDensity_apply _ hS,Measure.restrict_restrict hS]
  exact (hh _ (hS.inter hm) inter_subset_right).trans (measure_mono inter_subset_left)

def WeakFlux.surface [T2Space Ω] (hf : A.WeakFlux e ν) (ha : A.EuclideanArea μ)
    (he : A.Regular e) (hp : ∀ x, 0 < e x) {q : Ω → ℝ}
    (hq : A.Regular q) (hn : ∀ x, 0 ≤ q x) (hc : HasCompactSupport q) : SurfaceEnergy Ω where
  mu := μ
  lap := ν
  test := q
  e := e
  gradSq := A.gradSqOn (tsupport q) e
  pos := hp
  measurable := he.continuous.measurable
  test_nn := hn
  test_int := (hf.parts.testing ha hq hc).test
  grad_nn := fun x => by
    by_cases hx : x ∈ tsupport q
    · rw [gradSqOn,indicator_of_mem hx]
      exact sq_nonneg _
    · rw [gradSqOn,indicator_of_notMem hx]
  grad_meas := gradSqOn_measurable (A.finite_cover hc) (isClosed_tsupport q).measurableSet
  finite := by letI := hf.parts.locallyFinite; infer_instance
  lower := hf.lower_on ha he (A.finite_cover hc) (isClosed_tsupport q).measurableSet

end
end ZilberPink.Energy.PlaneAtlas
