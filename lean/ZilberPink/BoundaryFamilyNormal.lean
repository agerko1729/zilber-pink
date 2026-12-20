import ZilberPink.BoundaryFamilyEquation
import ZilberPink.BoundaryFamilyLink

/-! A normalized logarithmic gauge on the presented system. The
continued comparison extends jointly and intertwines the residues. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates HodgeMinors PlaneVariation LogDegree BoundaryPositivity DiskFlow Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Data E r} {s : E} {g : E → ℂ → ℂ} {T : ℂ × E → Mat r}

theorem elementwise {K : E → Mat r} (h : AnalyticAt ℂ K s) :
    (open scoped Matrix.Norms.Elementwise in AnalyticAt ℂ K s) := by
  have ht (i j : Fin r) : AnalyticAt ℂ (fun t => K t i j) s := ((LogDegree.entry i j).analyticAt _).comp h
  open scoped Matrix.Norms.Elementwise in
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (ht i)

omit [NormedSpace ℂ E] in
theorem nearby_slices {B : ℂ × E → Prop} (h : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → B t) :
    ∀ᶠ y in 𝓝 s, ∀ᶠ q in 𝓝[≠] (0:ℂ), B (q,y) := by
  obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hW] with y hy
  filter_upwards [nhdsWithin_le_nhds hU,self_mem_nhdsWithin] with z hz hn
  exact h (show (z,y) ∈ U ×ˢ W from ⟨hz,hy⟩) hn

theorem between_comp {A B C F G : ℂ → Mat r} {t : ℂ} (h : Between A B F t) (k : Between B C G t) :
    Between A C (fun z => G z * F z) t := by
  apply (k.fun_mul h).congr_deriv
  simp only [mul_sub,sub_mul,mul_assoc]
  abel

theorem between_inv {A B F : ℂ → Mat r} {t : ℂ} (h : Between A B F t) (hd : (F t).det ≠ 0) :
    Between B A (fun z => (F z)⁻¹) t := by
  apply (inverse_derivative h hd).congr_deriv
  have hu := isUnit_iff_ne_zero.mpr hd
  simp only [mul_sub,sub_mul,neg_mul,mul_assoc,(F t).mul_nonsing_inv hu,mul_one,
    (F t).nonsing_inv_mul_cancel_left _ hu,neg_sub_neg]

structure Normal (H : Data E r) (s : E) (g : E → ℂ → ℂ) where
  K : ℂ × E → Mat r
  A : ℂ × E → Mat r
  N : E → Mat r
  normal : ∀ᶠ y in 𝓝 s, NormalAt (fun q => A (q,y)) 0
  residue : Residues A s N
  gauge : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → (K t).det ≠ 0 ∧ AnalyticAt ℂ K t ∧
    Between (pull (g t.2) (H.coeff t.2)) (fun q => A (q,t.2)) (fun q => K (q,t.2)) t.1

variable {P : Finset ℂ} {V : Variation (AffineLine.model P) r} {p : Pole P}
  (J : V.EndBasis (line P) p) (R : Realization V (H.coeff s)) (D : Normal H s g)

def Normal.singular (t : ℂ × E) := logGauge J R t.1 * (T t)⁻¹ * (D.K t)⁻¹

theorem Normal.singular_solves (hg : g s = axis p) (hT : H.Link s g T) :
    ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 →
      let G := D.singular J R (T:=T)
      (G t).det ≠ 0 ∧ AnalyticAt ℂ G t ∧ Between (fun q => D.A (q,t.2)) (logPole (logResidue J)) (fun q => G (q,t.2)) t.1 := by
  filter_upwards [D.gauge,hT.solves,(continuous_fst.tendsto ((0:ℂ),s)).eventually
    (Metric.ball_mem_nhds 0 zero_lt_one)] with t hk ht hb hn
  have hu := mem_ball_zero_iff.mp hb
  obtain ⟨dk,hk,sk⟩ := hk hn
  obtain ⟨dt,ht,st,_⟩ := ht hn
  rw [hg] at st
  have hf := (logGauge_analytic J R hn hu).comp_of_eq (analyticAt_fst (p:=t)) rfl
  refine ⟨?_,(hf.fun_mul (analytic_inv_family ht dt)).fun_mul (analytic_inv_family hk dk),?_⟩
  · rw [singular,det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero (logGauge_det J R hn hu.le) (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr dt)).ne_zero)
      (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr dk)).ne_zero
  exact between_comp (between_inv sk dk) (between_comp (between_inv st dt) (logGauge_equation J R hn hu))

theorem Normal.exists_comparison (hg : g s = axis p) (hT : H.Link s g T) :
    ∃ C : ℂ × E → Mat r, (open scoped Matrix.Norms.Elementwise in AnalyticAt ℂ C (0,s)) ∧
      (∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → C t = D.singular J R (T:=T) t) ∧
      ∀ᶠ y in 𝓝 s, (C (0,y)).det ≠ 0 ∧ C (0,y) * D.N y = logResidue J * C (0,y) := by
  let A : ℂ × E → Mat r := fun t => logPole (logResidue J) t.1
  have hs := D.singular_solves J R hg hT
  have hc : Comparisons s D.A A (D.singular J R (T:=T)) := by
    filter_upwards [D.normal,nearby_slices hs] with y hy hh
    exact ⟨hy,normal_logPole (logResidue_spectrum J),hh.mono fun q h => ⟨h.2.2,h.1⟩⟩
  have ha : Residues A s (fun _ => logResidue J) := by
    refine Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hn
    exact (smul_inv_smul₀ (show q ≠ 0 from hn) (logResidue J)).symm
  exact hc.residue_gauge (hs.mono fun t h hn => elementwise (h hn).2.1) D.residue ha

end
end ZilberPink.Fuchsian.BoundaryFamily
