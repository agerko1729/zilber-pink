import ZilberPink.YDConformalArea
import ZilberPink.Energy.Upper

/-!
# The upper estimate in a conformal chart

The product cutoff is only locally Lipschitz. Test the
positive weak Laplacian on its common compact support.
-/

namespace ZilberPink.Energy.Cutoff

open Set Filter MeasureTheory Function

noncomputable section

variable {U B : Set ℂ} {μ : Measure ℂ} {ρ ψ e : ℂ → ℝ}

theorem estimate (hU : IsOpen U) (he : LocallyLipschitzOn U e) (hme : Measurable e) (he' : ∀ x ∈ U, 0 < e x)
    (hlap : Weak.Laplacian U (Weak.potential ∘ e) μ)
    (hψ : LocallyLipschitzOn U ψ) (hψ' : ∀ x ∈ B, ψ x ∈ Icc 0 1)
    (hB : IsCompact B) (hsub : B ⊆ U)
    (hm : Measurable ρ) (hc : ContinuousOn ρ B) (hp : ∀ x ∈ B, 0 < ρ x)
    (hd : ∀ᵐ x ∂volume.restrict B, ‖fderiv ℝ (Real.log ∘ e) x‖ ≤ ρ x)
    {A D T C V L : ℝ} (hA : 0 < A) (hL : ∀ s, |deriv (energy A) s| ≤ L)
    (ht : tsupport (test A ψ e) ⊆ B)
    (harea : (∫ x in B, (ρ x)^2) ≤ V * D)
    (hbase : (∫ x in B, ρ x * ‖fderiv ℝ ψ x‖) ≤ C * D / T) :
    Nonempty (CutoffEstimate ℂ D T A C V L (∫ y, test A ψ e y ∂μ)) := by
  have hB' := hB.isClosed.measurableSet
  have hmem : ∀ᵐ x ∂area B ρ, x ∈ B := ae_restrict_mem hB'
  letI : IsFiniteMeasure (area B ρ) := finite_area hB hc
  obtain ⟨M,hM⟩ := psi_bounded hU hB hsub hψ hc hp
  have hmeas := measurable_psiGrad hm ψ
  have hint : Integrable (psiGrad ψ ρ) (area B ρ) := Integrable.of_bound hmeas.aestronglyMeasurable M (hmem.mono hM)
  have hχ (x : ℂ) : chiGrad A e x ≤ L := hL _
  have hχ' (x : ℂ) : 0 ≤ chiGrad A e x := abs_nonneg _
  refine ⟨{
    area := area B ρ
    finite := inferInstance
    e := e
    psiGrad := psiGrad ψ ρ
    chiGrad := chiGrad A e
    pos := hmem.mono fun x hx => he' x (hsub hx)
    psi_nn := hmem.mono fun x hx => div_nonneg (norm_nonneg _) (hp x hx).le
    chi_nn := .of_forall hχ'
    chi_le := .of_forall hχ
    transition := hmem.mono fun x hx h => (energy_transition hA (he' x (hsub hx)) (abs_ne_zero.mp h)).1
    psi_int := hint
    psi_bound := (psi_integral hB' hm hp ψ).le.trans hbase
    area_bound := (area_total hB' hm).le.trans harea
    parts := ?_ }⟩
  let q := test A ψ e
  let H := gradient (Weak.potential ∘ e)
  let w := fun x => e x / (1+e x)^2
  let f := fun x => (psiGrad ψ ρ x + chiGrad A e x) * w x
  have hq := local_test hψ he he' A
  have hs := hlap.parts_local hU hq (hB.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hsub)
  change (∫ y, q y ∂μ) ≤ ∫ x, f x ∂area B ρ
  rw [hs,← Weak.pair_on ht,← integral_neg,area_integral hB' hm]
  have hfm : Measurable f := (hmeas.add (measurable_chiGrad hme A)).mul
    (hme.div ((measurable_const.add hme).pow_const 2))
  have hfi : IntegrableOn (fun x => f x * (ρ x)^2) B := by
    refine ((hc.pow 2).integrableOn_compact hB).bdd_mul hfm.aestronglyMeasurable (c := M+L) ?_
    filter_upwards [ae_restrict_mem hB'] with x hx
    have hepos := he' x (hsub hx)
    have hw : w x ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      nlinarith
    have hn : 0 ≤ w x := by unfold w; positivity
    unfold f
    rw [norm_mul,Real.norm_of_nonneg hn]
    calc
      _ ≤ ‖psiGrad ψ ρ x + chiGrad A e x‖ := mul_le_of_le_one_right (norm_nonneg _) hw
      _ ≤ ‖psiGrad ψ ρ x‖ + ‖chiGrad A e x‖ := norm_add_le _ _
      _ ≤ M+L := add_le_add (hM x hx) ((Real.norm_of_nonneg (hχ' x)).le.trans (hχ x))
  have hi : IntegrableOn (fun x => fderiv ℝ q x (H x)) B :=
    Weak.integrable_pair hU hB hsub hlap.measurable (hlap.integrable B hB hsub) hq
  apply integral_mono_ae hi.neg hfi
  filter_upwards [ae_restrict_mem hB',hd,(Weak.bounds_on_compact hU hψ hB hsub).2,
    (Weak.bounds_on_compact hU he hB hsub).2] with x hx hd' hψx hex
  exact differential_bound hψx hex (he' x (hsub hx)) (hψ' x hx) (hp x hx) hd' A

end
end ZilberPink.Energy.Cutoff
