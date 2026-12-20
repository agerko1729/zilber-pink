import ZilberPink.FlatFormVariation
import ZilberPink.PlaneVariationExistence
import ZilberPink.PlaneConjugateRegular
import ZilberPink.FiltrationSections

/-!
# Local filtration frames in the flat coordinates of a realization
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

def Adapted (R : Realization V A) (T : ℂ → Mat r) :=
  ∀ y p, R.filtration y p = step V.label (T (coord y)) p

theorem analytic_frame (R : Realization V A) (x : Space P) : AnalyticAt ℂ (R.C x) (coord x) := by
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp (R.equation_near x)
  have hd : DifferentiableOn ℂ (R.C x) (Metric.ball (coord x) s) :=
    fun _ ht => (h ht).2.differentiableAt.differentiableWithinAt
  exact hd.analyticAt (Metric.ball_mem_nhds _ hs)

def flat (R : Realization V A) (T : ℂ → Mat r) (x : Space P) (t : ℂ) := (R.C x t)⁻¹ * T t

theorem Adapted.flat_steps (h : Adapted R T) (x : Space P) :
    ∀ᶠ t in 𝓝 (coord x), line P t ∈ V.patch x ∧
      ∀ p, step V.label (flat R T x t) p = step V.label (V.H x (line P t)) p := by
  have hx := (V.openPatch _ _ (V.covers x)).and (R.overlap x)
  have hy := (line_curve P).near (coord_notMem x) (by rw [line_coord];exact hx)
  filter_upwards [hy,P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem x),R.equation_near x]
    with t hy ht hd
  let y := line P t
  let e := V.transition (V.covers y) hy.1
  have he : R.C y t * e.l = R.C x t := by simpa only [coord_line ht] using hy.2 hy.1
  refine ⟨hy.1,fun p => ?_⟩
  have hs (U B : Mat r) : step V.label (U*B) p = U.mulVec '' step V.label B p := columnSpace_mul ..
  have hk : step V.label (T t) p = step V.label (R.C x t * V.H x y) p := by
    have h' := h y p
    rw [Realization.filtration,show coord y = t from coord_line ht,← V.transition_step (V.covers y) hy.1 p,
      ← hs,← hs,← mul_assoc,he] at h'
    exact h'.symm
  rw [flat,hs,hk,← hs,← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.1),one_mul]

theorem flat_derivative (R : Realization V A) (x : Space P) (ht : AnalyticAt ℂ T (coord x)) :
    HasDerivAt (flat R T x) ((R.C x (coord x))⁻¹ * (deriv T (coord x) - A (coord x) * T (coord x))) (coord x) := by
  apply ((inverse_derivative (R.equation x) (R.det x)).fun_mul ht.differentiableAt.hasDerivAt).congr_deriv
  simp only [neg_mul,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (R.det x)),mul_sub]
  abel

end FlatForm
end
end ZilberPink.Fuchsian
