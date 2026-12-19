import ZilberPink.ZVMap
import ZilberPink.ZVDilatation

/-!
# The energy functional in fixed planar coordinates

Use the columns of the adjugate of the differential.
This gives the real-coordinate integrand for an
arbitrary competitor under a marked change of variable.
-/

namespace ZilberPink.Energy

open Set Matrix Complex Function MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder

noncomputable section

namespace Dilatation

def realColumn (L : ℂ →L[ℝ] ℂ) : ℂ := (L I).im • (1:ℂ) - (L 1).im • I

def imagColumn (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1).re • I - (L I).re • (1:ℂ)

theorem realColumn_image (L : ℂ →L[ℝ] ℂ) : L (realColumn L) = L.det • (1:ℂ) := by
  rw [realColumn,map_sub,map_smul,map_smul,det_eq]
  apply Complex.ext <;> simp [wedge] <;> ring

theorem imagColumn_image (L : ℂ →L[ℝ] ℂ) : L (imagColumn L) = L.det • I := by
  rw [imagColumn,map_sub,map_smul,map_smul,det_eq]
  apply Complex.ext <;> simp [wedge] <;> ring

end Dilatation

namespace Hermitian

open Dilatation

variable {r : ℕ}

theorem cartanSq_real_smul (H A : Mat r) (t : ℝ) : cartanSq H (t • A) = t^2 * cartanSq H A := by
  simp [cartanSq,Matrix.conjTranspose_smul,Matrix.trace_smul,pow_two,mul_assoc]

def movedDensity (N : ℂ → Mat r) (L : ℂ →L[ℝ] ℂ) (z : ℂ) :=
  (cartanSq (N z) (fderiv ℝ N z (realColumn L)) + cartanSq (N z) (fderiv ℝ N z (imagColumn L))) / |L.det|

theorem movedDensity_eq {f : ℂ → ℂ} {H : ℂ → Mat r} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ H (f z)) :
    movedDensity (H ∘ f) (fderiv ℝ f z) z = |(fderiv ℝ f z).det| * density H (f z) := by
  let L := fderiv ℝ f z
  have he (v : ℂ) : fderiv ℝ (H ∘ f) z v = fderiv ℝ H (f z) (L v) :=
    DFunLike.congr_fun (hh.hasFDerivAt.comp z hf.hasFDerivAt).fderiv v
  change movedDensity (H ∘ f) L z = |L.det| * _
  rw [movedDensity,he,he,realColumn_image,imagColumn_image,map_smul,map_smul,
    cartanSq_real_smul,cartanSq_real_smul,← mul_add]
  change L.det^2 * density H (f z) / |L.det| = _
  by_cases h : L.det = 0
  · simp [h]
  rw [div_eq_iff (abs_ne_zero.mpr h),← sq_abs L.det]
  ring

end Hermitian

namespace Cut.MarkedMap

open Hermitian

variable {F Ω Θ : Type*} [Group F] [TopologicalSpace Ω] [TopologicalSpace Θ]
  {r : ℕ} {X : FlatCover F Ω} {Y : FlatCover F Θ} {ρ : F →* Mat r}
  (φ : MarkedMap X Y) (M : FlatMetric Y ρ)

theorem movedDensity_at (p : Ω) :
    movedDensity ((φ.pull M).localForm p) (fderiv ℝ φ.base (X.z p)) (X.z p) =
      |(fderiv ℝ φ.base (X.z p)).det| * M.baseDensity (φ.base (X.z p)) := by
  have ht := (M.smooth (φ.lift p)).differentiableAt one_ne_zero
  have he := M.baseDensity_eq (φ.lift p)
  rw [φ.proj] at ht he
  rw [he]
  exact movedDensity_eq ((φ.smooth _ (X.proj p).property).differentiableAt one_ne_zero) ht

theorem total_in_reference {S : Set ℂ} (hs : MeasurableSet S) (hb : S ⊆ X.base) (g : ℂ → Ω)
    (hg : ∀ z ∈ S, X.z (g z) = z) :
    M.total (φ.base '' S) = ∫ z in S, movedDensity ((φ.pull M).localForm (g z)) (fderiv ℝ φ.base z) z := by
  have hf : ∀ x ∈ S, HasFDerivWithinAt φ.base (fderiv ℝ φ.base x) S x :=
    fun x hx => ((φ.smooth x (hb hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  unfold FlatMetric.total
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hf (φ.bij.injOn.mono hb)]
  refine setIntegral_congr_fun hs fun z hz => ?_
  have he := φ.movedDensity_at M (g z)
  rw [hg z hz] at he
  exact he.symm

end Cut.MarkedMap
end
end ZilberPink.Energy
