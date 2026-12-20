import ZilberPink.FirstMonodromyReturn
import ZilberPink.FirstMonodromyDerivative

/-! Differentiation of genuine framed monodromy and the resulting
single-valued infinitesimal gauge criterion. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Coordinates Filter PathCover Matrix
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable {r : ℕ} {D : Set ℂ} {x : D} {A : Z × ℂ → Mat r} {a : Z} {L : Z → Mat r}

theorem analytic_framedReturn (γ : Path x x) (ha : ∀ s, AnalyticAt ℂ A (a,(γ s).val))
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) : AnalyticAt ℂ (framedReturn A γ L) a := by
  obtain ⟨W,hW,rfl⟩ := exists_branches ha L
  exact ((analytic_inv_family hl hd).fun_mul (hW.analytic ha hl 1)).congr (hW.framedReturn_eq ha).symm

end

variable {r : ℕ} {D : Set ℂ} {x : D} {P : Finset ℂ} {A : ℂ × ℂ → Mat r} {a : ℂ} {L : ℂ → Mat r}

private theorem variation_identity (U X V Y : Mat r) (h : V.det ≠ 0) :
    -U⁻¹ * X * U⁻¹ * V + U⁻¹ * Y = U⁻¹ * (Y * V⁻¹ - X * U⁻¹) * V := by
  simp only [mul_sub,sub_mul,neg_mul,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),mul_one]
  exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm

theorem framedReturn_derivative (ha : ∀ z ∈ D, AnalyticAt ℂ A (a,z)) (hl : AnalyticAt ℂ L a)
    (hd : (L a).det ≠ 0) (γ : Path x x)
    (hm : AnalyticOnNhd ℂ (fun z => A (a,z)) D) (hb : AnalyticOnNhd ℂ (parameterDerivative A a) D) :
    let E := deriv L a * (L a)⁻¹
    HasDerivAt (framedReturn A γ L)
      ((L a)⁻¹ * ((solutionTable hm hb).transport.move γ E - E) * (linearTable hm).transport.move γ (L a)) a := by
  have hc := fun s => ha _ (γ s).property
  obtain ⟨W,hW,rfl⟩ := exists_branches hc L
  have ht := hW.firstJet ha hl hd
  have he := (solutionTable hm hb).endpoint ht.toSolution
  have hu := (linearTable hm).endpoint ht.toLinear
  have hk := (inverse_derivative hl.differentiableAt.hasDerivAt hd).fun_mul (hW.analytic hc hl 1).differentiableAt.hasDerivAt
  apply (hk.congr_of_eventuallyEq (hW.framedReturn_eq hc)).congr_deriv
  change (solutionTable hm hb).transport.move γ (deriv (W 0) a * (W 0 a)⁻¹) = deriv (W 1) a * (W 1 a)⁻¹ at he
  change (linearTable hm).transport.move γ (W 0 a) = W 1 a at hu
  rw [he,hu]
  exact variation_identity (W 0 a) (deriv (W 0) a) (W 1 a) (deriv (W 1) a) (ht.jet_det 1)

theorem derivative_eq_zero_iff_fixed (ha : ∀ z ∈ D, AnalyticAt ℂ A (a,z)) (hl : AnalyticAt ℂ L a)
    (hd : (L a).det ≠ 0) (γ : Path x x)
    (hm : AnalyticOnNhd ℂ (fun z => A (a,z)) D) (hb : AnalyticOnNhd ℂ (parameterDerivative A a) D) :
    let E := deriv L a * (L a)⁻¹
    HasDerivAt (framedReturn A γ L) 0 a ↔ (solutionTable hm hb).transport.move γ E = E := by
  let E := deriv L a * (L a)⁻¹
  let N := (solutionTable hm hb).transport.move γ E
  let U := (linearTable hm).transport.move γ (L a)
  have hU : U.det ≠ 0 := by
    obtain ⟨u,hu,h₀,h₁⟩ := (linearTable hm).transport.continuation γ (L a)
    change ((linearTable hm).transport.move γ (L a)).det ≠ 0
    rw [← h₁]
    exact hu.linear_det hm (h₀.symm ▸ hd) 1
  have h : HasDerivAt (framedReturn A γ L) ((L a)⁻¹ * (N-E) * U) a :=
    framedReturn_derivative ha hl hd γ hm hb
  change HasDerivAt _ _ _ ↔ N = E
  constructor
  · intro hz
    have ht := congrArg (fun M => L a * M * U⁻¹) (h.unique hz)
    apply sub_eq_zero.mp
    simpa only [mul_assoc,U.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hU),mul_one,
      (L a).mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hd),mul_zero,zero_mul] using ht
  intro he
  rwa [he,sub_self,mul_zero,zero_mul] at h

theorem loopCriterion_iff_derivative (ha : ∀ z ∈ D, AnalyticAt ℂ A (a,z)) (hl : AnalyticAt ℂ L a)
    (hd : (L a).det ≠ 0) (x : D) :
    LoopCriterion D (fun z => A (a,z)) (parameterDerivative A a) x (deriv L a * (L a)⁻¹) ↔
      ∀ γ : Path x x, HasDerivAt (framedReturn A γ L) 0 a := by
  have hm : AnalyticOnNhd ℂ (fun z => A (a,z)) D := fun z hz =>
    (ha z hz).comp (analyticAt_const.prod analyticAt_id)
  have hb : AnalyticOnNhd ℂ (parameterDerivative A a) D := fun z hz => analytic_parameterDerivative (ha z hz)
  rw [loopCriterion_iff_fixed hm hb]
  exact forall_congr' fun γ => (derivative_eq_zero_iff_fixed ha hl hd γ hm hb).symm

theorem framed_iff_derivative (ha : ∀ z ∉ P, AnalyticAt ℂ A (a,z)) (hl : AnalyticAt ℂ L a)
    (hd : (L a).det ≠ 0) (x : punctured P) :
    Framed P (fun z => A (a,z)) (parameterDerivative A a) x.val (deriv L a * (L a)⁻¹) ↔
      ∀ γ : Path x x, HasDerivAt (framedReturn A γ L) 0 a := by
  have hm : AnalyticOnNhd ℂ (fun z => A (a,z)) (punctured P) := fun z hz =>
    (ha z hz).comp (analyticAt_const.prod analyticAt_id)
  have hb : AnalyticOnNhd ℂ (parameterDerivative A a) (punctured P) := fun z hz => analytic_parameterDerivative (ha z hz)
  exact (framed_iff_loopCriterion hm hb x _).trans (loopCriterion_iff_derivative ha hl hd x)

end
end ZilberPink.Fuchsian.Infinitesimal
