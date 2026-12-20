import ZilberPink.ModularDescentDual
import ZilberPink.FirstMonodromyComparison

/-!
# Absolute determinants of return matrices of conjugate systems
-/

namespace ZilberPink.Fuchsian.FlatForm

open Matrix Coordinates Filter Infinitesimal DiskFlow PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A F : ℂ → Mat r} {x : punctured P} {L : Mat r}

theorem form_det {V : Variation (AffineLine.model P) r} (R : Realization V A) {z : ℂ} (hz : z ∉ P) :
    (form R z).det ≠ 0 := by
  let y := AffineLine.of z hz
  have he := congrArg Matrix.det (recovered R hz)
  have hn : (Q V y).det ≠ 0 := by
    have hh := HodgeMinors.formMatrix_det (V.polarized _ _ (V.covers y))
    rwa [HodgeMinors.formMatrix,det_transpose] at hh
  intro hv
  rw [det_mul,det_mul,hv,mul_zero,zero_mul] at he
  exact hn he.symm

theorem return_det_sq (ha : AnalyticOnNhd ℂ A (punctured P)) (h : Horizontal P A (dual A) F)
    (hd : (F x.val).det ≠ 0) (hL : L.det ≠ 0) (γ : Path x x) :
    (returnMatrix A γ L).det ^ 2 = 1 := by
  let H : Mat r →L[ℂ] Mat r := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := fun _ _ => rfl }
  have hb : AnalyticOnNhd ℂ (dual A) (punctured P) := fun t ht => ((H.analyticAt _).comp (ha t ht)).neg
  obtain ⟨u,hu,h₀,_⟩ := (linearTable ha).transport.continuation γ L
  have hd' := hu.linear_det ha (h₀.symm ▸ hL)
  let B := L.transpose * F x.val * L
  have hB : B.det ≠ 0 := by
    unfold B
    rw [det_mul,det_mul,det_transpose]
    exact mul_ne_zero (mul_ne_zero hL hd) hL
  have ht : Along (Between A (dual A)) γ (fun t => transform (u t) B) := by
    intro s
    obtain ⟨U,hU,he⟩ := hu s
    have hn : (U (γ s).val).det ≠ 0 := by rw [← he.self_of_nhds];exact hd' s
    have hc : ContinuousAt (fun z => (U z).det) (γ s).val :=
      continuous_id.matrix_det.continuousAt.comp hU.self_of_nhds.continuousAt
    refine ⟨fun z => transform (U z) B,?_,he.mono fun _ hh => congrArg (fun Z => transform Z B) hh⟩
    filter_upwards [hU,hc.eventually_ne hn] with z hU' hD
    exact derivative B hU' hD
  have hf := (comparisonTable ha hb).endpoint ht
  change (comparisonTable ha hb).transport.move γ (transform (u 0) B) = transform (u 1) B at hf
  rw [h₀,← transform_unique L B (F x.val) hL rfl,horizontal_endpoint ha hb h] at hf
  let X := returnMatrix A γ L
  have hX : L * X = u 1 := by
    unfold X
    rw [returnMatrix_eq (fun s => ha _ (γ s).property) hu h₀,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hL)]
  have he : X.transpose * B * X = B := by
    calc
      _ = (L * X).transpose * F x.val * (L * X) := by simp only [B,transpose_mul,mul_assoc]
      _ = B := by rw [hX,hf,transform_eq _ _ (hd' 1)]
  have he' := congrArg Matrix.det he
  rw [det_mul,det_mul,det_transpose] at he'
  have hi : X.det ^ 2 = 1 := mul_right_cancel₀ hB (by linear_combination he')
  exact hi

theorem return_det_norm (ha : AnalyticOnNhd ℂ A (punctured P)) (h : Horizontal P A (dual A) F)
    (hd : (F x.val).det ≠ 0) (hL : L.det ≠ 0) (γ : Path x x) :
    ‖(returnMatrix A γ L).det‖ = 1 := by
  let X := returnMatrix A γ L
  have hi : X.det ^ 2 = 1 := return_det_sq ha h hd hL γ
  have hn := congrArg norm hi
  rw [norm_pow,norm_one] at hn
  change ‖X.det‖ = 1
  nlinarith only [hn,norm_nonneg X.det]

end
end ZilberPink.Fuchsian.FlatForm
