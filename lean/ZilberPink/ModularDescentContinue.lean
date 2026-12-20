import ZilberPink.FirstMonodromyReturn
import ZilberPink.DiskGaugeAgreement

/-!
# Analytic continuation preserves scalar relations between fundamental solutions
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Matrix Coordinates Filter Set Metric unitInterval
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {D : Set ℂ} {r : ℕ} {A B U V : ℂ → Mat r} {x : D}

theorem analytic_of_linear {z : ℂ} (h : ∀ᶠ w in 𝓝 z, LinearAt A U w) : AnalyticAt ℂ U z := by
  obtain ⟨s,hs,hu⟩ := Metric.mem_nhds_iff.mp h
  exact (show DifferentiableOn ℂ U (ball z s) from fun _ ht =>
    (hu ht).differentiableAt.differentiableWithinAt).analyticAt (ball_mem_nhds _ hs)

private theorem zero_germ_near {z : ℂ} {f : ℂ → ℂ} (ha : AnalyticAt ℂ f z) :
    ∀ᶠ t in 𝓝 z, (∀ᶠ u in 𝓝 t, f u = 0) ↔ (∀ᶠ u in 𝓝 z, f u = 0) := by
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have hu : AnalyticOnNhd ℂ f (ball z s) := fun _ ht => h ht
  have he (w) (hw : w ∈ ball z s) : (∀ᶠ u in 𝓝 w, f u = 0) ↔ ∀ t ∈ ball z s, f t = 0 :=
    ⟨fun hh => hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hw hh,
      fun hh => (isOpen_ball.eventually_mem hw).mono hh⟩
  exact (isOpen_ball.eventually_mem (mem_ball_self hs)).mono fun t ht => (he t ht).trans (he z (mem_ball_self hs)).symm

theorem return_preserves {f : Mat r → Mat r → ℂ}
    (hf : ∀ {z : ℂ} {G H : ℂ → Mat r}, AnalyticAt ℂ G z → AnalyticAt ℂ H z →
      AnalyticAt ℂ (fun t => f (G t) (H t)) z)
    (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D) (γ : Path x x)
    (hu : ∀ᶠ t in 𝓝 x.val, LinearAt A U t) (hv : ∀ᶠ t in 𝓝 x.val, LinearAt B V t)
    (hd : (U x.val).det ≠ 0) (he : (V x.val).det ≠ 0) (h : ∀ᶠ t in 𝓝 x.val, f (U t) (V t) = 0) :
    ∀ᶠ t in 𝓝 x.val, f (U t * returnMatrix A γ (U x.val)) (V t * returnMatrix B γ (V x.val)) = 0 := by
  obtain ⟨u,hU,h₀,_⟩ := (linearTable ha).transport.continuation γ (U x.val)
  obtain ⟨v,hV,h₁,_⟩ := (linearTable hb).transport.continuation γ (V x.val)
  let E := fun s : I => ∃ G H : ℂ → Mat r, G (γ s).val = u s ∧ H (γ s).val = v s ∧
    (∀ᶠ t in 𝓝 (γ s).val, LinearAt A G t) ∧ (∀ᶠ t in 𝓝 (γ s).val, LinearAt B H t) ∧
    ∀ᶠ t in 𝓝 (γ s).val, f (G t) (H t) = 0
  have iff' (s : I) (G H : ℂ → Mat r) (hg : G (γ s).val = u s) (hh : H (γ s).val = v s)
      (hG : ∀ᶠ t in 𝓝 (γ s).val, LinearAt A G t) (hH : ∀ᶠ t in 𝓝 (γ s).val, LinearAt B H t) :
      E s ↔ ∀ᶠ t in 𝓝 (γ s).val, f (G t) (H t) = 0 := by
    refine ⟨?_,fun h => ⟨G,H,hg,hh,hG,hH,h⟩⟩
    rintro ⟨G',H',hg',hh',hG',hH',hk⟩
    filter_upwards [linear_eq_germ (ha _ (γ s).property) hG hG' (hg.trans hg'.symm),
      linear_eq_germ (hb _ (γ s).property) hH hH' (hh.trans hh'.symm),hk] with t ht ht' ht''
    rwa [ht,ht']
  have hE : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq _).mpr fun s => by
    obtain ⟨G,hG,hg⟩ := hU s
    obtain ⟨H,hH,hh⟩ := hV s
    have ht := (continuous_subtype_val.comp γ.continuous).tendsto s
    filter_upwards [hg,hh,ht.eventually (eventually_eventually_nhds.mpr hG),
      ht.eventually (eventually_eventually_nhds.mpr hH),
      ht.eventually (zero_germ_near (hf (analytic_of_linear hG) (analytic_of_linear hH)))] with t a b c d e
    exact propext ((iff' t G H a.symm b.symm c d).trans
      (e.trans (iff' s G H hg.self_of_nhds.symm hh.self_of_nhds.symm hG hH).symm))
  have hstart : E 0 := by unfold E; rw [γ.source,h₀,h₁]; exact ⟨U,V,rfl,rfl,hu,hv,h⟩
  have hend := (hE.apply_eq_of_preconnectedSpace 0 1) ▸ hstart
  have ht := iff' 1
  rw [γ.target] at ht
  apply (ht (fun t => U t * returnMatrix A γ (U x.val)) (fun t => V t * returnMatrix B γ (V x.val)) ?_ ?_ ?_ ?_).mp hend
  · dsimp only
    rw [returnMatrix_eq (fun s => ha _ (γ s).property) hU h₀,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
  · dsimp only
    rw [returnMatrix_eq (fun s => hb _ (γ s).property) hV h₁,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)]
  · exact hu.mono fun _ h => (h.mul_const _).congr_deriv (mul_assoc ..)
  exact hv.mono fun _ h => (h.mul_const _).congr_deriv (mul_assoc ..)

end
end ZilberPink.Fuchsian.Infinitesimal
