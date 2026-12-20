import ZilberPink.HiggsScalarEndSystem
import ZilberPink.HiggsScalarVariation
import ZilberPink.LineJetGerm

/-!
# A holomorphic representative modulo the filtration at a ramified end
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation HodgeMinors AffineLine DiskFlow FilteredLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r}
    {F : Global V (line_curve P)} {q : Pole P} {c : ℂ} {δ : ArithmeticDerivation}
    {B G H U K A : ℂ → Mat r}

private theorem discrepancy {a : Fin r → ℤ} {U G : Mat r}
    (hU : U.det ≠ 0) (h : FilteredLine.upper a U) (hG : G.det ≠ 0) :
    FilteredLine.upper a (δ.logMatrix G - U⁻¹ * δ.logMatrix (U*G) * U) := by
  have hu := isUnit_iff_ne_zero.mpr hU
  have he : δ.logMatrix G - U⁻¹ * δ.logMatrix (U*G) * U = -(U⁻¹ * δ.mat U) := by
    rw [logMatrix_mul hG]
    simp only [logMatrix,mul_add,add_mul,mul_assoc,nonsing_inv_mul _ hu,mul_one,nonsing_inv_mul_cancel_left _ _ hu]
    abel
  have hk : FilteredLine.upper a (δ.mat U) := fun i j hij => by simp only [mat,h i j hij,map_zero]
  rw [he]
  exact fun i j hij => by rw [Matrix.neg_apply,upper_mul (LineJet.upper_inverse hU h) hk i j hij,neg_zero]

local notation "E" => V.endBasis (line_curve P) q
local notation "D" => Variation.LogPuncture.D (Variation.EndBasis.G E)
local notation "s" => param q (Residue.Data.m D)

theorem UpperComparison.regular_logarithm (h : UpperComparison F q c U K A) (hp : ∀ z ∈ P, IsAlgebraic ℚ z)
    (hg : ArithmeticComparison F B G) (hh : FieldComparison F δ G H) :
    ∃ L : ℂ → Mat r, AnalyticAt ℂ L 0 ∧ ∀ᶠ t in l,
      FilteredLine.upper V.label (H (s t) - (U t)⁻¹ * L t * U t) := by
  let Z := fun t => U t * G (s t)
  have ht := (param_near q (D).pos).mono fun _ ht => ht.2
  have hv := param_rational q (D).m
  have hZ : RationalMatrix Z := h.rational.mul (RationalMatrix.pullback hg.regular hv ht)
  have hB : RationalMatrix (pull s B) := RationalMatrix.smul hv.deriv (RationalMatrix.pullback hg.source hv ht)
  have hode : ∀ᶠ t in l, (Z t).det ≠ 0 ∧ Between (pull s B) A Z t := by
    filter_upwards [h.equation,ht,self_mem_nhdsWithin] with t he ht hn
    refine ⟨?_,between_mul he.2 (pull_between (param_deriv q hn (D).m).differentiableAt (hg.ode _ ht))⟩
    rw [show Z t = _ from rfl,det_mul]
    exact mul_ne_zero he.1 (hg.det _ ht)
  have hr : ∀ᶠ t in l, IsAlgebraic ℚ t → δ.mat (pull s B t) = 0 := by
    filter_upwards [ht,self_mem_nhdsWithin] with t ht hn hu
    obtain ⟨ha,hb⟩ := param_algebraic q hp hu hn (D).m
    rw [pull,δ.mat_smul hb,δ.kills_equivariant hg.arithmetic ht ha,smul_zero]
  obtain ⟨L,hL,he⟩ := ArithmeticDerivation.regular_logarithm δ hZ hB hode hr h.normal
  let W := fun t => H (s t) - (U t)⁻¹ * L t * U t
  have ha : ∀ᶠ t in l, IsAlgebraic ℚ t → FilteredLine.upper V.label (W t) := by
    filter_upwards [ht,self_mem_nhdsWithin,he,h.equation] with t ht hn he hh' hv
    unfold W
    rw [he hv,hh.logarithm _ ht (param_algebraic q hp hv hn _).1]
    exact discrepancy hh'.1 (h.filtered _) (hg.det _ ht)
  refine ⟨L,hL,?_⟩
  filter_upwards [ht,self_mem_nhdsWithin,h.equation,hL.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    Rational.near ha] with t ht hn hd hf he
  have hH := (hh.analytic _ ht).continuousAt.comp (param_deriv q hn (D).m).continuousAt
  have hc : ContinuousAt W t :=
    hH.sub (((inverse_derivative hd.2 hd.1).continuousAt.mul hf.continuousAt).mul hd.2.continuousAt)
  intro i j hij
  exact eq_of_dense ((LogDegree.entry i j).continuous.continuousAt.comp hc) continuousAt_const
    (he.mono fun _ ht hu => ht hu i j hij)

end
end ZilberPink.ArithmeticDerivation
