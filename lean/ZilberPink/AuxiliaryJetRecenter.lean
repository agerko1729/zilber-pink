import ZilberPink.AuxiliaryJetShift

/-!
# Recentring a solution of the normalized differential equation

Only the normalized matrix must be analytic. Right
multiplication restores the identity initial value.
-/

namespace ZilberPink.Coordinates.Jets.Probe

open Filter Precision Locus MvPolynomial Separation Variation.ArithmeticPatch
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n r : ℕ}
local notation "ν" => n+r*r
variable {s : Finset (Fin (n+r*r))} {p : ℕ → PolyField (n+r*r)} {R : Rows n r}
local notation "β" => Probe s p R

variable (b : Probe (n := n) (r := r) s p R) {G : Set (Mat r)} (hG : RationalGroup G)

include hG in
theorem eventually_recenter (hm : ∀ᶠ t in 𝓝 0, twist b.φ t ∈ G) :
    ∀ᶠ t in 𝓝 0, ∃ c : β, c.index = b.index ∧ c.center = b.chart.c t ∧ ∀ᶠ u in 𝓝 0, twist c.φ u ∈ G := by
  let T := twist b.φ
  have hS : Continuous (fun w : Vec ν => (FrameTuple.matrix n r w).det) :=
    (show Continuous (FrameTuple.matrix n r) from
      continuous_pi fun i => continuous_pi fun j => continuous_apply (Fin.natAdd n (finProdFinEquiv (i,j)))).matrix_det
  have hd := (R.B.continuous_eval.continuousAt.comp b.chart.analytic.continuousAt).eventually_ne b.valid.regular
  have he := (hS.continuousAt.comp b.chart.analytic.continuousAt).eventually_ne b.valid.frame
  filter_upwards [b.chart.eventually_shift,hd,he,b.valid.analytic.eventually_analyticAt,
    b.valid.equation.eventually_nhds,hm.eventually_nhds] with t h hd he ha hE hm
  obtain ⟨C,hc⟩ := h
  let A := fun u => T (t+u)
  let L := (LinearMap.mulRight ℂ (T t)⁻¹).toContinuousLinearMap
  let φ := fun u => (A u)⁻¹
  have hT : AnalyticAt ℂ (fun u : Vec (dimension s) => t + u) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun u : Vec (dimension s) => t + u) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using hT.continuousAt.tendsto
  have hA : AnalyticAt ℂ A 0 := ha.comp_of_eq hT (add_zero t)
  have h₀ : A 0 = T t := congrArg T (add_zero t)
  have h₁ : T t ∈ G := hm.self_of_nhds
  have h₂ : ∀ᶠ u in 𝓝 0, A u ∈ G := ht.eventually hm
  have hL : twist φ =ᶠ[𝓝 0] L ∘ A := by
    filter_upwards [h₂] with u hu
    change (A u)⁻¹⁻¹ * (A 0)⁻¹ = A u * (T t)⁻¹
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hG.det_ne hu)),h₀]
  have hφ : R.On C.c φ := by
    refine ⟨C.center.symm ▸ hd,C.center.symm ▸ he,((L.analyticAt _).comp hA).congr hL.symm,?_,?_⟩
    · rw [hL.eq_of_nhds,Function.comp_apply,h₀]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hG.det_ne h₁))
    filter_upwards [hL.eventuallyEq_nhds,hA.eventually_analyticAt,ht.eventually hE] with u hh ha h v
    apply (DFunLike.congr_fun ((hh.fderiv_eq (𝕜 := ℂ)).trans
      (L.hasFDerivAt.comp u ha.differentiableAt.hasFDerivAt).fderiv) v).trans
    rw [hh.eq_of_nhds,hc,fderiv_comp_add_left]
    change fderiv ℂ (twist b.φ) (t+u) v * (T t)⁻¹ = -(_ * (twist b.φ (t+u) * (T t)⁻¹))
    rw [fderiv_comp_add_left,h v,neg_mul,mul_assoc]
  refine ⟨⟨b.index,b.chart.c t,C,φ,hφ⟩,rfl,rfl,?_⟩
  filter_upwards [h₂,hL] with u hu he
  rw [he]
  exact hG.mul_mem _ hu _ (hG.inv_mem h₁)

end
end ZilberPink.Coordinates.Jets.Probe
