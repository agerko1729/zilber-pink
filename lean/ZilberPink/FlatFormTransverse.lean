import ZilberPink.FlatFormSteps
import ZilberPink.PeriodZero

/-!
# Griffiths transversality in an adapted normalized presentation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FlatForm

open Matrix LogDegree AffineLine
variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {z : ℂ}

open PlaneVariation PuncturedLine PlaneFlag
variable {V : Variation (model P) r} {R : Realization V A} {T : ℂ → Mat r}

def col (j : Fin r) : Mat r →L[ℂ] Vec r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem Adapted.derivative_step (h : Adapted R T) (x : Space P) (ht : AnalyticAt ℂ T (coord x)) (j : Fin r) :
    col j (deriv T (coord x) - A (coord x) * T (coord x)) ∈ step V.label (T (coord x)) (V.label j-1) := by
  let z := coord x
  let F := flat R T x
  let J := center z
  let g := col j ∘ F ∘ J
  have hF : AnalyticAt ℂ F z := (analytic_inverse (analytic_frame R x) (R.det x)).fun_mul ht
  have hJ : J 0 = z := center_zero _
  have hg : AnalyticAt ℂ g 0 := ((col j).analyticAt _).comp (hF.comp_of_eq (analytic_center z) hJ)
  have hu := (tendsto_center z).eventually (h.flat_steps x)
  obtain ⟨B,hB⟩ := V.transversality x 1 (line P ∘ J) ((line_curve P) z (coord_notMem x)).plot
    (hu.mono fun _ h => h.1)
  have hs : ∀ᶠ t in 𝓝 0, g t ∈ step V.label ((V.H x ∘ (line P ∘ J)) t) (V.label j) := by
    filter_upwards [hu] with t ht
    change col j (F (J t)) ∈ step V.label (V.H x (line P (center z t))) (V.label j)
    rw [← ht.2]
    exact column_mem_step _ _ _
  let v : Vec 1 := fun _ => 1
  have hk := hB.sections (V.label j) g hg hs v
  let π : Vec 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hπ : HasFDerivAt J π 0 := π.hasFDerivAt.const_add z
  let U := deriv T z - A z * T z
  have hD : HasDerivAt F ((R.C x z)⁻¹ * U) (J 0) := by rw [hJ];exact flat_derivative R x ht
  have hd := ((col j).hasFDerivAt.comp 0 (hD.hasFDerivAt.comp 0 hπ)).fderiv
  have he : fderiv ℂ g 0 v = ((R.C x z)⁻¹).mulVec (col j U) := by
    rw [show fderiv ℂ g 0 = _ from hd]
    change col j ((1:ℂ) • ((R.C x z)⁻¹ * U)) = _
    rw [one_smul]
    rfl
  change fderiv ℂ g 0 v ∈ step V.label (V.H x (line P (J 0))) _ at hk
  rw [he,hJ,line_coord] at hk
  rw [← h x]
  refine ⟨_,hk,?_⟩
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (R.det x)),one_mulVec]

theorem Adapted.drop (h : Adapted R T) (hz : z ∉ P) (ht : AnalyticAt ℂ T z) (hd : (T z).det ≠ 0)
    {i j : Fin r} (he : V.label i < V.label j - 1) :
    ((T z)⁻¹ * (deriv T z - A z * T z)) i j = 0 :=
  (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr hd) _ _).mp (h.derivative_step (of z hz) ht j) i he.not_ge

end FlatForm
end
end ZilberPink.Fuchsian
