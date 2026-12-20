import ZilberPink.ArithmeticRetractGrowth
import ZilberPink.FirstMonodromyComparison

/-!
# Continuation of rectangular horizontal comparisons
-/

namespace ZilberPink.Fuchsian.Retract

open Matrix Filter Coordinates PathCover Infinitesimal Metric
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {P : Finset ℂ} {r s : ℕ} {A : ℂ → Mat r} {B : ℂ → Mat s} {F : ℂ → Rect s r}

private theorem local_const {G : ℂ → Rect s r} {z : ℂ} (h : ∀ᶠ t in 𝓝 z, HasDerivAt G 0 t) :
    ∀ᶠ t in 𝓝 z, G t = G z := by
  obtain ⟨d,hd,he⟩ := Metric.mem_nhds_iff.mp h
  refine (isOpen_ball.eventually_mem (mem_ball_self hd)).mono fun t ht => ?_
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hv => (he hv).differentiableAt.differentiableWithinAt) (fun _ hv => (he hv).deriv) ht (mem_ball_self hd)

private theorem between {z : ℂ} {V : ℂ → Mat s} {U : ℂ → Mat r}
    (ha : LinearAt A U z) (hb : LinearAt B V z) (hd : (V z).det ≠ 0)
    (h : HasDerivAt F (B z * F z - F z * A z) z) :
    HasDerivAt (fun t => (V t)⁻¹ * F t * U t) 0 z := by
  have he : HasDerivAt (fun t => (V t)⁻¹) (-((V z)⁻¹ * B z)) z := by
    apply (inverse_derivative hb hd).congr_deriv
    simp only [neg_mul,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),mul_one]
  apply (derivative_mul (derivative_mul he h) ha).congr_deriv
  simp only [Matrix.neg_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc]
  abel

theorem returns {x : punctured P} {L : Mat r} {N : Mat s} {K : Rect s r}
    (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured P))
    (hL : L.det ≠ 0) (hN : N.det ≠ 0) (h : Horizontal P A B F)
    (he : F x.val * L = N * K) (γ : Path x x) :
    returnMatrix B γ N * K = K * returnMatrix A γ L := by
  obtain ⟨u,hu,h₀,_⟩ := (linearTable ha).transport.continuation γ L
  obtain ⟨v,hv,h₁,_⟩ := (linearTable hb).transport.continuation γ N
  have hd := hv.linear_det hb (h₁.symm ▸ hN)
  let G := fun t : I => (v t)⁻¹ * F (γ t).val * u t
  have hh : IsLocallyConstant G := (IsLocallyConstant.iff_eventually_eq G).mpr fun t => by
    obtain ⟨U,hU,hU'⟩ := hu t
    obtain ⟨V,hV,hV'⟩ := hv t
    have hd' : (V (γ t).val).det ≠ 0 := by rw [← hV'.self_of_nhds];exact hd t
    have ht := (continuous_id.matrix_det.continuousAt.comp hV.self_of_nhds.continuousAt).eventually_ne hd'
    have hc := local_const (G:=fun y => (V y)⁻¹ * F y * U y) (z:=(γ t).val) (by
      filter_upwards [hU,hV,ht,(isOpen_punctured P).eventually_mem (γ t).property] with z hu hv hd hz
      exact between hu hv hd (h z hz))
    filter_upwards [hU',hV',((continuous_subtype_val.comp γ.continuous).tendsto t).eventually hc] with y a b c
    unfold G
    rw [a,b,hU'.self_of_nhds,hV'.self_of_nhds]
    exact c
  have hi := hh.apply_eq_of_preconnectedSpace 1 0
  simp only [G,γ.target,γ.source,h₀,h₁,Matrix.mul_assoc,he,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hN)] at hi
  have hi' : F x.val * u 1 = v 1 * K := by
    rw [← hi,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hd 1))]
  have hk : N⁻¹ * F x.val = K * L⁻¹ := by
    calc
      _ = N⁻¹ * (F x.val * L) * L⁻¹ := by simp only [Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),Matrix.mul_one]
      _ = _ := by rw [he,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hN)]
  rw [returnMatrix_eq (fun t => hb _ (γ t).property) hv h₁,
    returnMatrix_eq (fun t => ha _ (γ t).property) hu h₀,Matrix.mul_assoc,← hi',← Matrix.mul_assoc,hk,Matrix.mul_assoc]

end
end ZilberPink.Fuchsian.Retract
