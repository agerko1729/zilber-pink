import ZilberPink.HiggsScalarEndUpper
import ZilberPink.HiggsScalarNormal

/-!
# Normalized systems with a constant filtration near each ramified end
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation HodgeMinors AffineLine DiskFlow FilteredLine LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r}
    (F : Global V (line_curve P)) (q : Pole P) (c : ℂ)

private theorem normalized_change {K : ℂ → Mat r} {N : Mat r}
    (hK : AnalyticAt ℂ K 0) (hd : (K 0).det ≠ 0) (hN : UnitSpectrum N) :
    ∃ A, NormalAt A 0 ∧ ∀ᶠ t in l, Between A (fun z => z⁻¹ • N) K t := by
  let U := LogDegree.transport K N 0
  let A := fun t : ℂ => t⁻¹ • U t
  have hu : UnitSpectrum (U 0) := by rw [show U 0 = _ from transport_center ..]; exact hN.conjugate hd
  refine ⟨A,⟨U,analytic_transport hK hd,hu,?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [sub_zero,A,smul_smul,mul_inv_cancel₀ (show t ≠ 0 from ht),one_smul]
  filter_upwards [self_mem_nhdsWithin,hK.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,det_near hK hd]
    with t ht ha hb
  apply ha.differentiableAt.hasDerivAt.congr_deriv
  simp only [A,U,LogDegree.transport,sub_zero,smul_mul_assoc,mul_smul_comm,
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hb),smul_sub,smul_smul,
    inv_mul_cancel₀ (show t ≠ 0 from ht),one_smul,sub_sub_cancel]
  rfl

local notation "E" => V.endBasis (line_curve P) q
local notation "D" => Variation.LogPuncture.D (Variation.EndBasis.G E)
local notation "s" => param q (Residue.Data.m D)

structure UpperComparison (U K A : ℂ → Mat r) : Prop where
  rational : RationalMatrix U
  filtered : ∀ t, FilteredLine.upper V.label (U t)
  analytic : AnalyticAt ℂ K 0
  basis : (K 0).det ≠ 0
  comparison : ∀ᶠ t in l, endGauge F q c t = K t * U t
  normal : NormalAt A 0
  equation : ∀ᶠ t in l, (U t).det ≠ 0 ∧ Between (pull s F.connection) A U t

theorem exists_upperComparison (ha : F.Adapted) (hc : q.scale * c^(D).m = 1) (hn : c ≠ 0) :
    ∃ U K A, UpperComparison F q c U K A := by
  obtain ⟨U,K,hU,hu,hK,hk,he⟩ := rational_end_upper F q c ha hc hn
  let N := turn⁻¹ • (D).N
  have hN : UnitSpectrum N := by
    obtain ⟨n,h⟩ := (D).nilp
    exact nil_unit ⟨n,by rw [show N = _ from rfl,smul_pow,h,smul_zero]⟩
  obtain ⟨A,hA,hd⟩ := normalized_change hK hk hN
  have he' : ∀ᶠ t in l, U t = (K t)⁻¹ * endGauge F q c t := by
    filter_upwards [he,det_near hK hk] with t ht hk
    rw [ht,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hk)]
  refine ⟨U,K,A,hU,hu,hK,hk,he,hA,?_⟩
  filter_upwards [Rational.near he',endGauge_between F q c hn,det_near hK hk,he,hd] with t he' hg hk he hd
  have h₁ : (U t).det ≠ 0 := right_ne_zero_of_mul (show (K t).det * (U t).det ≠ 0 by
    rw [← det_mul,← he]; exact hg.1)
  have h₂ : Between A (nilResidue D) K t := by
    simpa only [Between,N,smul_smul,nilResidue] using hd
  have hb := between_mul (inverse_between h₂ hk) hg.2
  refine ⟨h₁,?_⟩
  unfold Between
  rw [he'.self_of_nhds]
  exact hb.congr_of_eventuallyEq he'

end
end ZilberPink.ArithmeticDerivation
