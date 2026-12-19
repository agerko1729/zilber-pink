import ZilberPink.AAYVelocity
import ZilberPink.ABFGerm

/-!
# An algebraic differential equation for the normalized discrepancy

The inverse frame in the differential equation is the matrix
in the affine tuple. No coordinate of the analytic comparison
frame is required as a coefficient.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Precision MvPolynomial Separation Variation.ArithmeticPatch
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n r m : ℕ}
local notation "ν" => n+r*r

def twist (φ : Vec m → Mat r) (v : Vec m) := (φ v)⁻¹ * φ 0

structure Rows (n r : ℕ) where
  A : Matrix (Fin (r*r)) (Fin (n+r*r)) (JetRing (n+r*r))
  B : JetRing (n+r*r)
  algA : ∀ i j e, IsAlgebraic ℚ ((A i j).coeff e)
  algB : ∀ e, IsAlgebraic ℚ (B.coeff e)

def Rows.value (R : Rows n r) (w v : Vec ν) : Mat r :=
  (eval w R.B)⁻¹ • (framePack r).symm ((R.A.map (eval w)).mulVec v)

structure Rows.On (R : Rows n r) (c : Vec m → Vec ν) (φ : Vec m → Mat r) : Prop where
  regular : eval (c 0) R.B ≠ 0
  frame : (FrameTuple.matrix n r (c 0)).det ≠ 0
  analytic : AnalyticAt ℂ (twist φ) 0
  start : twist φ 0 = 1
  equation : ∀ᶠ t in 𝓝 0, ∀ v, fderiv ℂ (twist φ) t v =
    -((FrameTuple.matrix n r (c t))⁻¹ * R.value (c t) (fderiv ℂ c t v) * twist φ t)

private theorem entry {φ : Vec m → Mat r} {t : Vec m} (h : AnalyticAt ℂ φ t) (i j : Fin r) :
    AnalyticAt ℂ (fun u => φ u i j) t :=
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp h

private theorem twist_diff {φ : Vec m → Mat r} (h : AnalyticAt ℂ φ 0) (hd : (φ 0).det ≠ 0) :
    AnalyticAt ℂ (twist φ) 0 ∧ ∀ᶠ t in 𝓝 0, ∀ v,
      φ t * fderiv ℂ (twist φ) t v = -(fderiv ℂ φ t v * twist φ t) := by
  have ha : AnalyticAt ℂ (twist φ) 0 := analyticAt_matrix fun i j =>
    analytic_mul_frame (B := fun _ => φ 0) (analytic_inverse_frame (entry h) hd) (fun _ _ => analyticAt_const) i j
  have he : (fun t => φ t * twist φ t) =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [(analytic_det_frame (entry h)).continuousAt.eventually_ne hd] with t ht
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht)
  refine ⟨ha,?_⟩
  filter_upwards [h.eventually_analyticAt,ha.eventually_analyticAt,he.eventuallyEq_nhds] with t h h' he v
  have hd := derivativeAt_mul (fun i j => (entry h i j).differentiableAt) (fun i j => (entry h' i j).differentiableAt) v
  rw [derivativeAt_congr he,← fderiv_matrix h.differentiableAt,← fderiv_matrix h'.differentiableAt] at hd
  have hz : derivativeAt (fun _ : Vec m => φ 0) t v = 0 := by
    ext i j
    exact DFunLike.congr_fun (fderiv_const_apply (φ 0 i j)) v
  rw [hz] at hd
  exact eq_neg_of_add_eq_zero_left hd.symm

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

theorem exists_rows :
    ∃ R : Rows n r, ∀ᶠ w in 𝓝 (D.graph x), ∀ (m : ℕ) (c : Vec m → Vec ν), c 0 = w → AnalyticAt ℂ c 0 →
      (∀ᶠ t in 𝓝 0, RepresentsBase (L := L) (c t)) → R.On c (D.marking ∘ c) := by
  obtain ⟨A,B,hA,hB,h⟩ := D.polynomial_connection
  let R : Rows n r := ⟨A,B,hA,hB⟩
  let p := parameter (r := r) (L := L)
  let F := M.chart L.j ∘ L.g
  let π := Locus.selectMap (Fin.castAdd (r*r) : Fin n → Fin ν)
  have hp : Tendsto p (𝓝 (D.graph x)) (𝓝 0) := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto
  have hF : AnalyticAt ℂ F 0 := L.plot.analytic_chart L.chart.self_of_nhds
  have hd : (D.marking (D.graph x)).det ≠ 0 := by rw [D.marking_one,Matrix.det_one]; exact one_ne_zero
  have ht : Continuous (fun T : Mat r => T.det) := continuous_id.matrix_det
  have hn := (ht.continuousAt.comp D.marking_analytic.continuousAt).eventually_ne hd
  have hh := D.near_marking_differential.and (h.and (D.near_marking_mul.and (hn.and
    (D.marking_analytic.eventually_analyticAt.and (D.parameter_analytic.eventually_analyticAt.and (hp.eventually hF.eventually_analyticAt))))))
  refine ⟨R,?_⟩
  filter_upwards [hh.eventually_nhds] with w hh m c hc ha he
  let φ := D.marking ∘ c
  have ht : Tendsto c (𝓝 0) (𝓝 w) := hc ▸ ha.continuousAt.tendsto
  have hφ : AnalyticAt ℂ φ 0 := (ht.eventually hh).self_of_nhds.2.2.2.2.1.comp ha
  have hd : (φ 0).det ≠ 0 := (ht.eventually hh).self_of_nhds.2.2.2.1
  obtain ⟨hT,hT'⟩ := twist_diff hφ hd
  have he' : (F ∘ p) ∘ c =ᶠ[𝓝 0] π ∘ c := he
  have hdata : ∀ᶠ t in 𝓝 0, eval (c t) B ≠ 0 ∧ (FrameTuple.matrix n r (c t)).det ≠ 0 ∧ ∀ v,
      fderiv ℂ (twist φ) t v = -((FrameTuple.matrix n r (c t))⁻¹ * R.value (c t) (fderiv ℂ c t v) * twist φ t) := by
    filter_upwards [ht.eventually hh,ha.eventually_analyticAt,he'.eventuallyEq_nhds,hT'] with t hh ha he hT
    obtain ⟨hdiff,hB,⟨hC,hC'⟩,hd,hφ,hp,hF⟩ := hh
    obtain ⟨hB,hA⟩ := hB he.eq_of_nhds
    let C := D.comparisonFrame (c t)
    let S := FrameTuple.matrix n r (c t)
    have hs : C * φ t = S := hC'
    have hS : S.det ≠ 0 := by rw [← hs,Matrix.det_mul]; exact mul_ne_zero hC hd
    refine ⟨hB,hS,fun v => ?_⟩
    have he := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ (hF.comp hp).differentiableAt ha.differentiableAt,
      fderiv_comp _ π.differentiableAt ha.differentiableAt,π.fderiv,
      fderiv_comp _ hF.differentiableAt hp.differentiableAt] at he
    have he' := hdiff (fderiv ℂ c t v) (DFunLike.congr_fun he v)
    have hV : R.value (c t) (fderiv ℂ c t v) = C * fderiv ℂ φ t v := by
      apply (framePack r).injective
      rw [Rows.value,map_smul,ContinuousLinearEquiv.apply_symm_apply,show R.A = A from rfl,hA,
        Matrix.smul_mulVec,smul_smul,inv_mul_cancel₀ hB,one_smul,← he']
      rw [show fderiv ℂ φ t = _ from fderiv_comp _ hφ.differentiableAt ha.differentiableAt]
      rfl
    have h' := congrArg (fun T => S⁻¹ * (C * T)) (hT v)
    dsimp only at h'
    rw [← mul_assoc C,hs,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hS),
      mul_neg,mul_neg,← mul_assoc C,← hV,← mul_assoc] at h'
    exact h'
  exact ⟨hdata.self_of_nhds.1,hdata.self_of_nhds.2.1,hT,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    hdata.mono fun _ h => h.2.2⟩

end
end ZilberPink.Coordinates.Jets
