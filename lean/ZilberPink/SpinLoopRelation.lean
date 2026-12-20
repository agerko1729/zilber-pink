import ZilberPink.SpinLoopReturn
import ZilberPink.SpinGraphBranch

/-! Continuation of the projective correspondence through paired analytic branches. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open unitInterval
private def equation (i : Fin 3) (G : Mat 3) (H : Mat 2) : ℂ :=
  G i 0 * H 1 1 ^ 2 - G i 1 * H 1 1 * H 1 0 + G i 2 * H 1 0 ^ 2

private theorem eqn_iff (i : Fin 3) (G : Mat 3) (H : Mat 2) (hd : H.det ≠ 0) :
    equation i G H = 0 ↔ (G * sym H⁻¹) i 0 = 0 := by
  have he : equation i G H = (G * sym H.adjugate) i 0 := by
    simp [equation,adjugate_fin_two,mul_apply,Fin.sum_univ_three,sym]; ring
  have hs : H.adjugate = H.det • H⁻¹ := by
    rw [←one_mul H⁻¹,←smul_mul_assoc,←adjugate_mul,mul_assoc,H.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd),mul_one]
  have hu : sym (H.det • H⁻¹) = H.det^2 • sym H⁻¹ := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [sym] <;> ring
  rw [he,hs,hu,mul_smul_comm]
  exact mul_eq_zero_iff_left (pow_ne_zero _ hd)

variable {D E : Set ℂ} {A G : ℂ → Mat 3} {B H : ℂ → Mat 2} {x : D} {y : E}

private theorem analytic_equation (i : Fin 3) {u : ℂ} (hg : AnalyticAt ℂ G u) (hh : AnalyticAt ℂ H u) :
    AnalyticAt ℂ (fun z => equation i (G z) (H z)) u := by
  have a := LogDegree.analytic_entry hg
  have b := LogDegree.analytic_entry hh
  exact (((a i 0).mul ((b 1 1).pow 2)).sub (((a i 1).mul (b 1 1)).mul (b 1 0))).add
    ((a i 2).mul ((b 1 0).pow 2))

theorem related_return (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B E)
    (γ : Path x x) (δ : Path y y) (L : I → ℂ → ℂ)
    (hL : ∀ r, AnalyticAt ℂ (L r) (γ r).val ∧ L r (γ r).val = (δ r).val ∧ ∀ᶠ s in 𝓝 r, L r =ᶠ[𝓝 (γ s).val] L s)
    {f : ℂ → ℂ} (h₀ : L 0 =ᶠ[𝓝 x.val] f) (h₁ : L 1 =ᶠ[𝓝 x.val] f)
    (hG : ∀ᶠ t in 𝓝 x.val, LinearAt A G t) (hH : ∀ᶠ t in 𝓝 y.val, LinearAt B H t)
    (hd : (G x.val).det ≠ 0) (he : (H y.val).det ≠ 0) (hV : (returnMatrix B δ (H y.val)).det ≠ 0)
    {j : Fin 3} (hr : ∀ᶠ t in 𝓝 x.val, Related j (G t) (H (f t))) :
    ∀ᶠ t in 𝓝 x.val, Related j (G t * returnMatrix A γ (G x.val)) (H (f t) * returnMatrix B δ (H y.val)) := by
  have hl := hL 0
  rw [γ.source,δ.source] at hl
  have hm : ∀ᶠ t in 𝓝 x.val, (H (f t)).det ≠ 0 := by
    have ht := (analytic_of_linear hH).comp_of_eq hl.1 hl.2.1
    have hc : ContinuousAt (fun t => (H (L 0 t)).det) x.val := continuous_id.matrix_det.continuousAt.comp ht.continuousAt
    filter_upwards [hc.eventually_ne (by rwa [hl.2.1]),h₀] with t ht he
    rwa [he] at ht
  apply eventually_all.mpr
  intro i
  by_cases hi : i = j
  · exact Eventually.of_forall fun _ hh => (hh hi).elim
  have hi' : ∀ᶠ t in 𝓝 x.val, equation i (G t) (H (L 0 t)) = 0 := by
    filter_upwards [hr,hm,h₀] with t ht hu hv
    rw [hv,eqn_iff _ _ _ hu]
    exact ht i hi
  have hp := paired_return (f:=equation i) (fun a b => analytic_equation i a b)
    ha hb γ δ L hL hG hH hd he hi'
  filter_upwards [hp,hm,h₁] with t ht hu hv _
  rw [hv,eqn_iff _ _ _ (by rw [det_mul];exact mul_ne_zero hu hV)] at ht
  exact ht

end
end ZilberPink.Fuchsian.SpinSquare
