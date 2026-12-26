import ZilberPink.Spectrum.Presentations.Component
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recognizing a point from the relative law

A probability law of finite second moment gives an integrable envelope
for both oriented calls on the positive half-line. Its support can be
unbounded. See §B3 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Transport.Law
open MeasureTheory Filter Set
open scoped Topology
variable (P : Law)

private theorem integrated_residual (x : ℝ) :
    IntegrableOn (fun t => residual t x) (Ioi 0) ∧ (∫ t in Ioi 0, residual t x) = x^2/2 := by
  have hf : Continuous (fun t => residual t x) := by unfold residual; fun_prop
  have ho (t : ℝ) (ht : t ∈ Ioi 0 \ Ioc 0 |x|) : residual t x = 0 :=
    max_eq_right (sub_nonpos.mpr (le_of_not_ge fun h => ht.2 ⟨ht.1,h⟩))
  refine ⟨hf.integrableOn_Ioc.of_forall_diff_eq_zero measurableSet_Ioi ho,?_⟩
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ho]
  calc
    _ = ∫ t in Ioc 0 |x|, |x|-t :=
      setIntegral_congr_fun measurableSet_Ioc (fun t ht => max_eq_left (sub_nonneg.mpr ht.2))
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (abs_nonneg x),
        intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
        intervalIntegral.integral_const,integral_id,smul_eq_mul]
      nlinarith only [sq_abs x]

private theorem residual_prod :
    Integrable (Function.uncurry residual) ((volume.restrict (Ioi 0)).prod P.μ) := by
  have hf : Continuous (Function.uncurry residual) := by unfold Function.uncurry residual; fun_prop
  refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x => (integrated_residual x).1,?_⟩
  have he (t x : ℝ) : ‖residual t x‖ = residual t x := Real.norm_of_nonneg (le_max_right _ _)
  simpa only [Function.uncurry,he,(integrated_residual _).2] using P.sq_integrable.div_const 2

theorem firstAbove_integrable : IntegrableOn P.firstAbove (Ioi 0) := by
  refine P.residual_prod.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact P.residual_integral_eq ht.le

theorem integral_firstAbove : (∫ t in Ioi 0, P.firstAbove t) = P.second / 2 := by
  calc
    _ = ∫ t in Ioi 0, ∫ x, residual t x ∂P.μ :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => (P.residual_integral_eq ht.le).symm)
    _ = _ := by
      rw [integral_integral_swap P.residual_prod]
      simp only [(integrated_residual _).2,integral_div,second]

theorem firstAbove_zero_limit : Tendsto P.firstAbove atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun _ ht => P.firstAbove_nonneg ht) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => P.second / t) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [le_div_iff₀ ht,firstAbove,← P.residual_integral_eq ht.le,← integral_mul_const]
  apply integral_mono ((P.residual_integrable ht.le).mul_const t) P.sq_integrable
  intro x
  by_cases hx : |x| ≤ t
  · simpa [residual,max_eq_right (sub_nonpos.mpr hx)] using sq_nonneg x
  exact (mul_le_mul (residual_bounds ht.le x).2 (le_of_not_ge hx) ht.le (abs_nonneg x)).trans_eq
    ((pow_two |x|).symm.trans (sq_abs x))

end ZilberPink.Transport.Law

namespace ZilberPink.Spectrum.Presentation.Shifted
open Transport Filter
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {X : Type*} [Lattice X] (T : Shifted L X) {O x y : X}
local notation "c" => Asymptotic.const (L : Filter α)

/-- Domination on the nonnegative half-line already suffices. -/
def tails_of_law_le (P : Law)
    (h : ∀ t, 0 ≤ t → T.call O x t ≤ c (P.test false t))
    (k : ∀ t, 0 ≤ t → T.call x O t ≤ c (P.test true t)) : T.Tails O x where
  f := P.firstAbove
  integrable := P.firstAbove_integrable
  vanishes := P.firstAbove_zero_limit
  forward t ht := by
    refine (h t ht).trans ((Asymptotic.const_le _ _ _).mpr ?_)
    exact le_add_of_nonneg_right (MeasureTheory.integral_nonneg fun _ => le_max_right _ _)
  reverse t ht := by
    refine (k t ht).trans ((Asymptotic.const_le _ _ _).mpr ?_)
    exact le_add_of_nonneg_left (MeasureTheory.integral_nonneg fun _ => le_max_right _ _)

def tails_of_law (P : Law)
    (h : ∀ t, T.call O x t = c (P.test false t))
    (k : ∀ t, T.call x O t = c (P.test true t)) : T.Tails O x :=
  T.tails_of_law_le P (fun t _ => (h t).le) (fun t _ => (k t).le)

/-- Once both points exist, forward calls at all thresholds identify
the relative law uniquely. -/
theorem Tails.law_eq {T : Shifted L X} (H : T.Tails O x) (J : T.Tails O y) (P : Law)
    (h : ∀ t, T.call x y t = c (P.test false t)) :
    (T.laws O).law H.point J.point = P :=
  Law.ext_test fun t => Asymptotic.const_injective (L : Filter α) ((H.call_eq J t).symm.trans (h t))

end
end ZilberPink.Spectrum.Presentation.Shifted
