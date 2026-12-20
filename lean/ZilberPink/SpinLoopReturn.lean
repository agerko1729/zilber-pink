import ZilberPink.ModularDescentContinue

/-! Analytic relations of fundamental solutions persist around a pair of loops joined by moving germs. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Metric unitInterval
variable {D E' : Set ℂ} {r q : ℕ} {A U : ℂ → Mat r} {B V : ℂ → Mat q} {x : D} {y : E'}

private theorem zero_germ_near {z : ℂ} {f : ℂ → ℂ} (ha : AnalyticAt ℂ f z) :
    ∀ᶠ t in 𝓝 z, (∀ᶠ u in 𝓝 t, f u = 0) ↔ (∀ᶠ u in 𝓝 z, f u = 0) := by
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have hu : AnalyticOnNhd ℂ f (ball z s) := fun _ ht => h ht
  have he (w) (hw : w ∈ ball z s) : (∀ᶠ u in 𝓝 w, f u = 0) ↔ ∀ t ∈ ball z s, f t = 0 :=
    ⟨fun hh => hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hw hh,
      fun hh => (isOpen_ball.eventually_mem hw).mono hh⟩
  exact (isOpen_ball.eventually_mem (mem_ball_self hs)).mono fun t ht => (he t ht).trans (he z (mem_ball_self hs)).symm

theorem paired_return {f : Mat r → Mat q → ℂ}
    (hf : ∀ {z : ℂ} {G : ℂ → Mat r} {H : ℂ → Mat q}, AnalyticAt ℂ G z → AnalyticAt ℂ H z →
      AnalyticAt ℂ (fun t => f (G t) (H t)) z)
    (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B E') (γ : Path x x) (δ : Path y y)
    (L : I → ℂ → ℂ) (hL : ∀ r, AnalyticAt ℂ (L r) (γ r).val ∧ L r (γ r).val = (δ r).val ∧
      ∀ᶠ s in 𝓝 r, L r =ᶠ[𝓝 (γ s).val] L s)
    (hu : ∀ᶠ t in 𝓝 x.val, LinearAt A U t) (hv : ∀ᶠ t in 𝓝 y.val, LinearAt B V t)
    (hd : (U x.val).det ≠ 0) (he : (V y.val).det ≠ 0) (h : ∀ᶠ t in 𝓝 x.val, f (U t) (V (L 0 t)) = 0) :
    ∀ᶠ t in 𝓝 x.val, f (U t * returnMatrix A γ (U x.val)) (V (L 1 t) * returnMatrix B δ (V y.val)) = 0 := by
  obtain ⟨u,hU,h₀,_⟩ := (linearTable ha).transport.continuation γ (U x.val)
  obtain ⟨v,hV,h₁,_⟩ := (linearTable hb).transport.continuation δ (V y.val)
  let E := fun s : I => ∃ (G : ℂ → Mat r) (H : ℂ → Mat q), G (γ s).val = u s ∧ H (δ s).val = v s ∧
    (∀ᶠ t in 𝓝 (γ s).val, LinearAt A G t) ∧ (∀ᶠ t in 𝓝 (δ s).val, LinearAt B H t) ∧
    ∀ᶠ t in 𝓝 (γ s).val, f (G t) (H (L s t)) = 0
  have iff' (s : I) (G : ℂ → Mat r) (H : ℂ → Mat q) (hg : G (γ s).val = u s) (hh : H (δ s).val = v s)
      (hG : ∀ᶠ t in 𝓝 (γ s).val, LinearAt A G t) (hH : ∀ᶠ t in 𝓝 (δ s).val, LinearAt B H t) :
      E s ↔ ∀ᶠ t in 𝓝 (γ s).val, f (G t) (H (L s t)) = 0 := by
    refine ⟨?_,fun h => ⟨G,H,hg,hh,hG,hH,h⟩⟩
    rintro ⟨G',H',hg',hh',hG',hH',hk⟩
    have hl : Tendsto (L s) (𝓝 (γ s).val) (𝓝 (δ s).val) := (hL s).2.1 ▸ (hL s).1.continuousAt.tendsto
    filter_upwards [linear_eq_germ (ha _ (γ s).property) hG hG' (hg.trans hg'.symm),
      hl.eventually (linear_eq_germ (hb _ (δ s).property) hH hH' (hh.trans hh'.symm)),hk] with t ht ht' ht''
    rwa [ht,ht']
  have hE : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq _).mpr fun s => by
    obtain ⟨G,hG,hg⟩ := hU s
    obtain ⟨H,hH,hh⟩ := hV s
    have ht := (continuous_subtype_val.comp γ.continuous).tendsto s
    filter_upwards [hg,hh,ht.eventually (eventually_eventually_nhds.mpr hG),
      ((continuous_subtype_val.comp δ.continuous).tendsto s).eventually (eventually_eventually_nhds.mpr hH),(hL s).2.2,
      ht.eventually (zero_germ_near (hf (analytic_of_linear hG)
        ((analytic_of_linear hH).comp_of_eq (hL s).1 (hL s).2.1)))] with t a b c d l e
    have ht' : (∀ᶠ u in 𝓝 (γ t).val, f (G u) (H (L t u)) = 0) ↔
        (∀ᶠ u in 𝓝 (γ t).val, f (G u) (H (L s u)) = 0) :=
      eventually_congr (l.mono fun _ h => by rw [h])
    exact propext ((iff' t G H a.symm b.symm c d).trans
      ((ht'.trans e).trans (iff' s G H hg.self_of_nhds.symm hh.self_of_nhds.symm hG hH).symm))
  have hstart : E 0 := by unfold E; rw [γ.source,δ.source,h₀,h₁]; exact ⟨U,V,rfl,rfl,hu,hv,h⟩
  have hend := (hE.apply_eq_of_preconnectedSpace 0 1) ▸ hstart
  have ht := iff' 1
  rw [γ.target,δ.target] at ht
  apply (ht (fun t => U t * returnMatrix A γ (U x.val)) (fun t => V t * returnMatrix B δ (V y.val)) ?_ ?_ ?_ ?_).mp hend
  · dsimp only
    rw [returnMatrix_eq (fun s => ha _ (γ s).property) hU h₀,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
  · dsimp only
    rw [returnMatrix_eq (fun s => hb _ (δ s).property) hV h₁,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)]
  · exact hu.mono fun _ h => (h.mul_const _).congr_deriv (mul_assoc ..)
  exact hv.mono fun _ h => (h.mul_const _).congr_deriv (mul_assoc ..)

end
end ZilberPink.Fuchsian.SpinSquare
