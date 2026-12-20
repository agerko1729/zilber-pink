import ZilberPink.HiggsScalarEndLogarithm
import ZilberPink.HiggsGermVertical

/-!
# Ramified end condition for derivatives of an arithmetic comparison
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation HodgeMinors AffineLine DiskFlow FilteredLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r}
    {F : Global V (line_curve P)} (q : Pole P) {δ : ArithmeticDerivation}
    {B G H : ℂ → Mat r}

private theorem betti_eq (F : Global V (line_curve P)) (T : ℂ → Mat r) {u : ℂ} (hu : u ∉ P) :
    F.realization.bettiEnd T (line P u) = F.F u * T u * (F.F u)⁻¹ := by
  rw [Realization.bettiEnd,coord_line hu]
  change (F.C (line P u) u)⁻¹ * T u * F.C (line P u) u = _
  rw [F.C_self,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.basis u))]

private theorem betti_preserves (ha : F.Adapted) {u : ℂ} (hu : u ∉ P)
    {T : Mat r} (he : FilteredLine.upper V.label T) :
    F.F u * T * (F.F u)⁻¹ ∈ parabolic V.label (V.H (line P u) (line P u)) := by
  let y := line P u
  let W : ℂ → Mat r := fun _ => T
  have hh := (F.realization.mem_fieldEnd W y 0).mpr (fun p => by
    rw [add_zero,F.adapted_filtration ha]
    exact (upper_iff _).mp he p)
  change EndHodge.pack (F.realization.bettiEnd W y) ∈ step (EndHodge.label V.label) (EndHodge.action (V.H y y)) 0 at hh
  rw [EndHodge.step_iff (V.polarized _ _ (V.covers y)).basis,EndHodge.unpack_pack,endFiltration_zero] at hh
  simpa only [y,betti_eq F W hu,W] using hh

private theorem betti_sub (M R K U L T : Mat r) (he : M = R*K*U) (hu : U.det ≠ 0) :
    M * (T - U⁻¹*L*U) * M⁻¹ = M * T * M⁻¹ - R * (K*L*K⁻¹) * R⁻¹ := by
  simp only [he,mul_sub,sub_mul,Matrix.mul_inv_rev,mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu)]

local notation "E" => V.endBasis (line_curve P) q
local notation "D" => Variation.LogPuncture.D (Variation.EndBasis.G E)
local notation "s" => param q (Residue.Data.m D)

theorem FieldComparison.tame (hp : ∀ t∈ P, IsAlgebraic ℚ t) (ha : F.Adapted)
    (hg : ArithmeticComparison F B G) (hh : FieldComparison F δ G H) :
    HiggsGerm.TameAt (F.realization.bettiEnd H) E := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq q.scale⁻¹ (D).pos
  have hc' : q.scale * c^(D).m = 1 := by rw [hc,mul_inv_cancel₀ q.scale_ne]
  have hn : c ≠ 0 := by rintro rfl; rw [zero_pow (D).pos.ne',mul_zero] at hc'; exact zero_ne_one hc'
  obtain ⟨U,K,A,h⟩ := exists_upperComparison F q c ha hc' hn
  obtain ⟨L,hL,hu⟩ := h.regular_logarithm hp hg hh
  let W := fun t => K t * L t * (K t)⁻¹
  have hw : AnalyticAt ℂ W 0 := (h.analytic.fun_mul hL).fun_mul (LogDegree.analytic_inverse h.analytic h.basis)
  have he : ∀ᶠ t in l, let x := line P (s t)
      F.realization.bettiEnd H x - (E).ramified (c*t) * W t * ((E).ramified (c*t))⁻¹ ∈ parabolic V.label (V.H x x) := by
    filter_upwards [hu,h.comparison,h.equation,param_near q (D).pos,self_mem_nhdsWithin] with t ht hc he hp hn'
    let R := (E).ramified (c*t)
    have hR : IsUnit R.det := isUnit_iff_ne_zero.mpr ((E).ramified_det (mul_ne_zero hn hn'))
    have hb : F.F (s t) = R * K t * U t := by
      rw [mul_assoc,← hc,endGauge_eq F q c hc',mul_nonsing_inv_cancel_left _ _ hR]
    have hl := betti_preserves ha hp.2 ht
    rw [betti_sub _ _ _ _ _ _ hb he.1] at hl
    simpa only [betti_eq F H hp.2] using hl
  refine ⟨fun t => W (c⁻¹*t),?_,?_⟩
  · have hh : AnalyticAt ℂ (fun t => W (c⁻¹*t)) 0 :=
      (show AnalyticAt ℂ W (c⁻¹*0) by simpa using hw).comp (analyticAt_const.fun_mul analyticAt_id)
    open scoped Matrix.Norms.Elementwise in
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => LogDegree.analytic_entry hh i j
  filter_upwards [(scale_tends (inv_ne_zero hn)).eventually he] with t ht
  simpa only [← place_eq q c hc',mul_inv_cancel_left₀ hn] using ht

end
end ZilberPink.ArithmeticDerivation
