import ZilberPink.PlaneVariationGlobal
import ZilberPink.HodgeResidueMap

/-! Horizontal comparisons extend through the logarithmic charts. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Filter Matrix HodgeMinors Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d e : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} {P : Finset ℂ}
    (V : Variation M d) (W : Variation M e)

def FlatMap (P : Finset ℂ) (f : ℂ → X) (A : ℂ → Matrix (Fin e) (Fin d) ℂ) : Prop :=
  ∀ z ∉ P, ∀ᶠ t in 𝓝 z, W.patchMatrix (f z) (f t) * A t = A z * V.patchMatrix (f z) (f t)

variable {V W} {A : ℂ → Matrix (Fin e) (Fin d) ℂ}

theorem FlatMap.at_end (hA : FlatMap V W P f A) {q : Pole P} (D : V.EndBasis f q) (E : W.EndBasis f q) :
    ∃ B : Matrix (Fin e) (Fin d) ℂ, E.G.D.L * B = B * D.G.D.L ∧
      ∀ z ∈ q.region, z ∉ P → (E.B z)⁻¹ * A z * D.B z = B := by
  let w := powerDisk 0 q.radius.r 1
  let b := q.back ∘ w
  have ha (t : ℂ) (ht : t ≠ 0) (hr : ‖t‖ < 1) :
      ∀ᶠ u in 𝓝 t, W.patchMatrix (f (b t)) (f (b u)) * A (b u) = A (b t) * V.patchMatrix (f (b t)) (f (b u)) := by
    have he : w t = q.scale * t := by simp [w,powerDisk,Pole.scale]
    have hn : w t ≠ 0 := he.symm ▸ mul_ne_zero q.scale_ne ht
    have hh : b t ∉ P := by
      apply q.radius.avoid
      change 0 < ‖w t - 0‖ ∧ ‖w t - 0‖ < 2*q.radius.r
      rw [sub_zero,he,norm_mul,q.norm_scale]
      exact ⟨mul_pos q.radius.pos (norm_pos_iff.mpr ht),by nlinarith only [hr,q.radius.pos]⟩
    have hc : ContinuousAt b t := ((q.analytic_back hn).comp (analytic_powerDisk ..)).continuousAt
    exact hc.eventually (hA _ hh)
  obtain ⟨B,_,hl,he⟩ := D.G.exists_constant_map E.G (A ∘ b) ha
  refine ⟨B,hl,fun z hz hn => ?_⟩
  have hv := he _ (q.param_ne hz hn) (q.param_lt hz)
  simpa only [Variation.EndBasis.B,Function.comp_apply,E.G.inv_diskBasis,b,w,q.powerDisk_param,q.back_u] using hv

namespace Global

variable {hf : Curve M P f} (F : Global V hf) (G : Global W hf)

def map (A : ℂ → Matrix (Fin e) (Fin d) ℂ) (z : ℂ) := (G.F z)⁻¹ * A z * F.F z

theorem map_at_end (hA : FlatMap V W P f A) (q : Pole P) :
    ∃ B : Matrix (Fin e) (Fin d) ℂ, ∀ z ∈ q.region, z ∉ P →
      F.map G A z = G.reverse (.inr q) z * B * F.gauge (.inr q) z := by
  let D := V.endBasis hf q
  let E := W.endBasis hf q
  obtain ⟨B,_,he⟩ := hA.at_end D E
  refine ⟨B,fun z hz hn => ?_⟩
  rw [← he z hz hn]
  change _ = (G.F z)⁻¹ * E.B z * ((E.B z)⁻¹ * A z * D.B z) * ((D.B z)⁻¹ * F.F z)
  simp only [map,Matrix.mul_assoc,(E.B z).mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr (E.det z)),
    (D.B z).mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr (D.det z))]

theorem map_native (hA : FlatMap V W P f A) {z : ℂ} (hz : z ∉ P) :
    F.map G A =ᶠ[𝓝 z] fun t => G.reverse (.inl (f z)) t * A z * F.gauge (.inl (f z)) t := by
  filter_upwards [hA z hz,hf.near hz (V.openPatch _ _ (V.covers (f z))),
    hf.near hz (W.openPatch _ _ (W.covers (f z)))] with t ht hv hw
  change _ = (G.F t)⁻¹ * (W.patchMatrix (f z) (f t))⁻¹ * A z *
    ((V.patchMatrix (f z) (f t))⁻¹⁻¹ * F.F t)
  rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (V.patchMatrix_det hv)),← Matrix.mul_assoc,
    Matrix.mul_assoc _ (A z),← ht,Matrix.mul_assoc (G.F t)⁻¹,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (W.patchMatrix_det hw))]
  rfl

private theorem analytic_product {r s k : ℕ} {z : ℂ}
    {B : ℂ → Matrix (Fin r) (Fin s) ℂ} {C : ℂ → Matrix (Fin s) (Fin k) ℂ}
    (hB : AnalyticAt ℂ B z) (hC : AnalyticAt ℂ C z) :
    AnalyticAt ℂ (fun t => B t * C t) z := by
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB i) l).fun_mul
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hC l) j)

theorem analytic_map (hA : FlatMap V W P f A) {z : ℂ} (hz : z ∉ P) :
    AnalyticAt ℂ (F.map G A) z :=
  ((analytic_product (analytic_product (G.reverse_analytic (i := .inl (f z)) ⟨hz,W.covers _⟩)
    (analyticAt_const (v := A z))) (F.gauge_analytic (i := .inl (f z)) ⟨hz,V.covers _⟩))).congr
    (F.map_native G hA hz).symm

theorem analytic_map_puncture (hA : FlatMap V W P f A) {z : ℂ} (hz : z ∈ P) :
    ∃ a : ℂ → Matrix (Fin e) (Fin d) ℂ, AnalyticAt ℂ a z ∧ a =ᶠ[𝓝[≠] z] F.map G A := by
  let q : Pole P := some ⟨z,hz⟩
  have hq : z ∈ q.region := Pole.center hz
  obtain ⟨B,hB⟩ := F.map_at_end G hA q
  refine ⟨_,analytic_product (analytic_product (G.reverse_analytic (i := .inr q) hq)
    (analyticAt_const (v := B))) (F.gauge_analytic (i := .inr q) hq),?_⟩
  filter_upwards [nhdsWithin_le_nhds (q.opened.mem_nhds hq),Fuchsian.eventually_off P z] with t ht hn
  exact (hB t ht hn).symm

theorem mero_map_infinity (hA : FlatMap V W P f A) (i : Fin e) (j : Fin d) :
    MeromorphicAt (fun t : ℂ => F.map G A t⁻¹ i j) 0 := by
  obtain ⟨B,hB⟩ := F.map_at_end G hA none
  have hm : MeromorphicAt (fun t : ℂ => (G.reverse (.inr none) t⁻¹ * B * F.gauge (.inr none) t⁻¹) i j) 0 := by
    simp only [Matrix.mul_apply]
    refine MeromorphicAt.fun_sum fun k _ => ?_
    exact (MeromorphicAt.fun_sum fun l _ => (G.mero_inv i l).mul (MeromorphicAt.const (B l k) 0)).mul (F.mero k j)
  refine hm.congr ?_
  filter_upwards [Pole.near_back (none : Pole P)] with t ht
  rw [hB t⁻¹ ht.1 ht.2]

end Global
end
end ZilberPink.Coordinates.PlaneVariation
