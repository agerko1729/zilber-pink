import ZilberPink.YGTesting
import ZilberPink.YGProduct
import ZilberPink.YGIntegral
import ZilberPink.Energy.Upper

/-!
# The global mass estimate for a product cutoff

Both integrals are taken over the same compact subset
of the total space. The differential bound only has to
hold almost everywhere on this subset.
-/

namespace ZilberPink.Energy.PlaneAtlas

open MeasureTheory Set Filter Function

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  {A : PlaneAtlas Ω} {μ ν : Measure Ω} {U : Set ℂ} {ψ ρ : ℂ → ℝ} {e : Ω → ℝ} {B : Set Ω}
  {D T K C V L : ℝ}

theorem cutoff_estimate (hU : IsOpen U) (hp : ∀ x, A.proj x ∈ U) (ha : A.EuclideanArea μ)
    (he : A.Regular e) (he' : ∀ x, 0 < e x) (hl : A.Laplacian (Weak.potential ∘ e) ν)
    (hψ : LocallyLipschitzOn U ψ) (hψ' : ∀ x ∈ B, ψ (A.proj x) ∈ Icc 0 1)
    (hB : IsCompact B) (ht : tsupport (A.test K ψ e) ⊆ B)
    (hm : Measurable ρ) (hc : ContinuousOn ρ U) (hr : ∀ x ∈ U, 0 < ρ x)
    (hd : ∀ᵐ x ∂μ.restrict B, ‖A.diff (Real.log ∘ e) x‖ ≤ ρ (A.proj x))
    (hK : 0 < K) (hL : ∀ s, |deriv (Cutoff.energy K) s| ≤ L)
    (harea : (∫ x in B, (ρ (A.proj x))^2 ∂μ) ≤ V * D)
    (hbase : (∫ x in B, ρ (A.proj x) * ‖fderiv ℝ ψ (A.proj x)‖ ∂μ) ≤ C * D / T) :
    Nonempty (CutoffEstimate Ω D T K C V L (∫ x, A.test K ψ e x ∂ν)) := by
  letI := ha.locallyFinite
  have hB' := hB.isClosed.measurableSet
  have hmem : ∀ᵐ x ∂A.conformal μ B ρ, x ∈ B := ae_restrict_mem hB'
  have hi : IntegrableOn (fun x => (ρ (A.proj x))^2) B μ :=
    ((hc.comp A.cont.continuousOn (fun x _ => hp x)).pow 2).integrableOn_compact hB
  letI : IsFiniteMeasure (A.conformal μ B ρ) := finite_conformal hB' hi
  have hs : A.proj '' B ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact hp x
  obtain ⟨M,hM⟩ := Cutoff.psi_bounded hU (hB.image A.cont) hs hψ (hc.mono hs) (fun x hx => hr x (hs hx))
  let p := Cutoff.psiGrad ψ ρ ∘ A.proj
  let c := fun x => |deriv (Cutoff.energy K) (Real.log (e x))|
  have hbnd (x : Ω) (hx : x ∈ B) : ‖p x‖ ≤ M := hM _ (mem_image_of_mem _ hx)
  have hme := he.continuous.measurable
  have hpm : Measurable p := (Cutoff.measurable_psiGrad hm ψ).comp A.cont.measurable
  have hcm : Measurable c := (((Cutoff.smooth_energy K).continuous_deriv (by simp)).measurable.comp hme.log).norm
  have hχ (x : Ω) : c x ≤ L := hL _
  have hχ' (x : Ω) : 0 ≤ c x := abs_nonneg _
  have hpos (x : Ω) : 0 < ρ (A.proj x) := hr _ (hp x)
  refine ⟨{
    area := A.conformal μ B ρ
    finite := inferInstance
    e := e
    psiGrad := p
    chiGrad := c
    pos := .of_forall he'
    psi_nn := .of_forall fun x => div_nonneg (norm_nonneg _) (hpos x).le
    chi_nn := .of_forall hχ'
    chi_le := .of_forall hχ
    transition := .of_forall fun x h => (Cutoff.energy_transition hK (he' x) (abs_ne_zero.mp h)).1
    psi_int := Integrable.of_bound hpm.aestronglyMeasurable M (hmem.mono hbnd)
    psi_bound := (psi_conformal hB' hm (fun x _ => hpos x) ψ).le.trans hbase
    area_bound := (total_conformal hB' hm).le.trans harea
    parts := ?_ }⟩
  let q := A.test K ψ e
  let f := fun x => (p x+c x) * (e x/(1+e x)^2)
  have hreg := regular_proj hp hψ
  have htest := hl.testing ha (regular_test hreg he he' K) (hB.of_isClosed_subset (isClosed_tsupport q) ht)
  change (∫ x, q x ∂ν) ≤ ∫ x, f x ∂A.conformal μ B ρ
  rw [htest.parts_on ht,integral_conformal hB' hm]
  have hfm : Measurable f := (hpm.add hcm).mul (hme.div ((measurable_const.add hme).pow_const 2))
  have hfi : IntegrableOn (fun x => f x * (ρ (A.proj x))^2) B μ := by
    refine hi.bdd_mul hfm.aestronglyMeasurable (c := M+L) ?_
    filter_upwards [ae_restrict_mem hB'] with x hx
    have hex := he' x
    have hw : e x/(1+e x)^2 ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      nlinarith
    have hn : 0 ≤ e x/(1+e x)^2 := by positivity
    unfold f
    rw [norm_mul,Real.norm_of_nonneg hn]
    calc
      _ ≤ ‖p x+c x‖ := mul_le_of_le_one_right (norm_nonneg _) hw
      _ ≤ ‖p x‖ + ‖c x‖ := norm_add_le _ _
      _ ≤ M+L := add_le_add (hbnd x hx) ((Real.norm_of_nonneg (hχ' x)).le.trans (hχ x))
  apply integral_mono_ae htest.pair.neg.integrableOn hfi
  filter_upwards [ae_restrict_mem hB',hd,hreg.ae_diff ha hB,he.ae_diff ha hB] with x hx hd' hψx hex
  exact differential_bound hψx hex (he' x) (hψ' x hx) (hpos x) hd' K

theorem cutoff_estimate_counted (hU : IsOpen U) (hp : ∀ x, A.proj x ∈ U) (ha : A.EuclideanArea μ)
    (he : A.Regular e) (he' : ∀ x, 0 < e x) (hl : A.Laplacian (Weak.potential ∘ e) ν)
    (hψ : LocallyLipschitzOn U ψ) (hψ' : ∀ x ∈ B, ψ (A.proj x) ∈ Icc 0 1)
    (hB : IsCompact B) (ht : tsupport (A.test K ψ e) ⊆ B)
    (hm : Measurable ρ) (hc : ContinuousOn ρ U) (hr : ∀ x ∈ U, 0 < ρ x)
    (hd : ∀ᵐ x ∂μ.restrict B, ‖A.diff (Real.log ∘ e) x‖ ≤ ρ (A.proj x))
    (hK : 0 < K) (hL : ∀ s, |deriv (Cutoff.energy K) s| ≤ L)
    {d : ℕ} {P : ℝ} (hn : ∀ z, (A.fiber B z).ncard ≤ d)
    {W : Set ℂ} (hW : MeasurableSet W) (hw : W ⊆ U) (hw' : MapsTo A.proj B W)
    (hi : IntegrableOn (fun z => (ρ z)^2) W) (hi' : IntegrableOn (fun z => ρ z * ‖fderiv ℝ ψ z‖) W)
    (hv : (∫ z in W, (ρ z)^2) ≤ V * P) (hb : (∫ z in W, ρ z * ‖fderiv ℝ ψ z‖) ≤ C * P / T) :
    Nonempty (CutoffEstimate Ω ((d:ℝ)*P) T K C V L (∫ x, A.test K ψ e x ∂ν)) := by
  have hf := A.finite_cover hB
  have hs := hB.isClosed.measurableSet
  refine cutoff_estimate hU hp ha he he' hl hψ hψ' hB ht hm hc hr hd hK hL ?_ ?_
  · calc
      _ ≤ (d:ℝ) * ∫ z in W, (ρ z)^2 := (ha.integral_le hf hs hW hw' hn hi fun _ _ => sq_nonneg _).2
      _ ≤ (d:ℝ) * (V * P) := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
      _ = _ := by ring
  · calc
      _ ≤ (d:ℝ) * ∫ z in W, ρ z * ‖fderiv ℝ ψ z‖ :=
        (ha.integral_le hf hs hW hw' hn hi' fun x hx => mul_nonneg (hr x (hw hx)).le (norm_nonneg _)).2
      _ ≤ (d:ℝ) * (C * P / T) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = _ := by ring

end
end ZilberPink.Energy.PlaneAtlas
