import ZilberPink.BKUSymmetrySpace
import ZilberPink.BKUSymmetryNormalizer

/-! The infinitesimal flag symmetries continue around every ordinary loop. -/

namespace ZilberPink.Fuchsian

open Coordinates Infinitesimal Matrix Filter Set Metric unitInterval
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace CurveSymmetry

variable {D : Set ℂ} {x : D} {r : ℕ} {a : Fin r → ℤ} {A U : ℂ → Mat r} {S : Mat r}

private theorem zero_germ_near {z : ℂ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ → F} (ha : AnalyticAt ℂ f z) :
    ∀ᶠ t in 𝓝 z, (∀ᶠ u in 𝓝 t, f u = 0) ↔ (∀ᶠ u in 𝓝 z, f u = 0) := by
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have hu : AnalyticOnNhd ℂ f (ball z s) := fun _ ht => h ht
  have he (w) (hw : w ∈ ball z s) : (∀ᶠ u in 𝓝 w, f u = 0) ↔ ∀ t ∈ ball z s, f t = 0 :=
    ⟨fun hh => hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hw hh,
      fun hh => (isOpen_ball.eventually_mem hw).mono hh⟩
  exact (isOpen_ball.eventually_mem (mem_ball_self hs)).mono fun t ht => (he t ht).trans (he z (mem_ball_self hs)).symm

theorem return_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {K : ℂ → Mat r → F}
    (hk : ∀ z ∈ D, ∀ G : ℂ → Mat r, AnalyticAt ℂ G z → (G z).det ≠ 0 →
      AnalyticAt ℂ (fun t => K t (G t)) z)
    (ha : AnalyticOnNhd ℂ A D) (γ : Path x x)
    (hu : ∀ᶠ t in 𝓝 x.val, LinearAt A U t) (hd : (U x.val).det ≠ 0)
    (h : ∀ᶠ t in 𝓝 x.val, K t (U t) = 0) :
    ∀ᶠ t in 𝓝 x.val, K t (U t * returnMatrix A γ (U x.val)) = 0 := by
  obtain ⟨u,hU,h₀,_⟩ := (linearTable ha).transport.continuation γ (U x.val)
  let E := fun s : I => ∃ G : ℂ → Mat r, G (γ s).val = u s ∧
    (∀ᶠ t in 𝓝 (γ s).val, LinearAt A G t) ∧ ∀ᶠ t in 𝓝 (γ s).val, K t (G t) = 0
  have iff' (s : I) (G : ℂ → Mat r) (hg : G (γ s).val = u s) (hG : ∀ᶠ t in 𝓝 (γ s).val, LinearAt A G t) :
      E s ↔ ∀ᶠ t in 𝓝 (γ s).val, K t (G t) = 0 := by
    refine ⟨?_,fun h => ⟨G,hg,hG,h⟩⟩
    rintro ⟨G',hg',hG',hk⟩
    filter_upwards [linear_eq_germ (ha _ (γ s).property) hG hG' (hg.trans hg'.symm),hk] with t ht ht'
    rwa [ht]
  have hE : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq _).mpr fun s => by
    obtain ⟨G,hG,hg⟩ := hU s
    have ht := (continuous_subtype_val.comp γ.continuous).tendsto s
    have hg' := hg.self_of_nhds.symm
    have hn : (G (γ s).val).det ≠ 0 := hg' ▸ hU.linear_det ha (h₀.symm ▸ hd) s
    have hc := hk _ (γ s).property G (analytic_of_linear hG) hn
    filter_upwards [hg,ht.eventually (eventually_eventually_nhds.mpr hG),
      ht.eventually (zero_germ_near hc)] with t hgt hGt he
    exact propext ((iff' t G hgt.symm hGt).trans (he.trans (iff' s G hg' hG).symm))
  have hstart : E 0 := by unfold E; rw [γ.source,h₀]; exact ⟨U,rfl,hu,h⟩
  have hend := (hE.apply_eq_of_preconnectedSpace 0 1) ▸ hstart
  have ht := iff' 1
  rw [γ.target] at ht
  apply (ht (fun t => U t * returnMatrix A γ (U x.val)) ?_ ?_).mp hend
  · dsimp only
    rw [returnMatrix_eq (fun s => ha _ (γ s).property) hU h₀,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
  exact hu.mono fun _ h => (h.mul_const _).congr_deriv (mul_assoc ..)

theorem minors_mul (C A : Mat r) (e : RationalChange r) :
    minors a (C * e.l) A S = minors a C A (e.act S) := by
  have he : sandwich (C * e.l) (C * e.l)⁻¹ S = sandwich C C⁻¹ (e.act S) := by
    change (C * e.l) * S * (C * e.l)⁻¹ = C * (e.l * S * e.v) * C⁻¹
    simp only [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv e.lv, mul_assoc]
  funext i
  simp only [minors,LinearMap.coe_mk,AddHom.coe_mk,he]

end CurveSymmetry

open AffineLine PathCover CurveSymmetry

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r}
    {V : Variation (model P) r} (R : Realization V A) (x : Space P)

theorem Realization.return_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {K : ℂ → Mat r → F} (hk : ∀ z ∉ P, ∀ G : ℂ → Mat r, AnalyticAt ℂ G z → (G z).det ≠ 0 →
      AnalyticAt ℂ (fun t => K t (G t)) z)
    (h : ∀ᶠ t in 𝓝 (coord x), K t (R.C x t) = 0) {e : RationalChange r} (he : e ∈ V.monodromyGroup x) :
    ∀ᶠ t in 𝓝 (coord x), K t (R.C x t * e.l) = 0 := by
  let y : punctured P := ⟨coord x,coord_notMem x⟩
  obtain ⟨g,hg⟩ := (V.loopMatrices_range (classicalLine P) y).superset ⟨e,he,rfl⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  have hm : returnMatrix A γ (R.C x (coord x)) = e.l := by
    change returnMatrix A γ (R.C (of y.val y.property) y.val) = _
    rw [R.returnMatrix_eq_betti γ,hγ,hg]
  rw [← hm]
  exact CurveSymmetry.return_zero hk (fun _ ht => R.analytic_connection ht) γ
    ((R.equation_near x).mono fun _ ht => ht.2) (R.det x) h

theorem Realization.normalizes_symmetries : V.algebraicMonodromy x ⊆ normalizer (R.symmetries x) := by
  apply matrixClosure_le_complex_normalizer
  intro e he S hS
  have hh := R.return_zero x (K := fun t C => minors V.label C (A t) S)
    (fun z hz G hG hd => analytic_minors _ _ hG hd (R.analytic_connection hz)) hS he
  exact hh.mono fun t ht => (minors_mul _ _ e).symm.trans ht

end
end ZilberPink.Fuchsian
