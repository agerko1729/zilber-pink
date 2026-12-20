import ZilberPink.FirstMonodromyLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variation of constants measured on ordinary segments
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

def path (a b : ℂ) (s : ℝ) : ℂ := a + s • (b-a)

theorem deriv_path (a b : ℂ) (s : ℝ) : HasDerivAt (path a b) (b-a) s := by
  simpa only [path,id_eq,one_smul] using ((hasDerivAt_id' s).smul_const (b-a)).const_add a

theorem path_mem {V : Set ℂ} {a b : ℂ} {s : ℝ} (h : Convex ℝ V) (ha : a ∈ V) (hb : b ∈ V)
    (hs : s ∈ Icc 0 1) : path a b s ∈ V :=
  h.add_smul_sub_mem ha hb hs

def pull (W : Mat r) : Mat r →ₗ[ℂ] Mat r where
  toFun X := W⁻¹ * X * W
  map_add' _ _ := by rw [mul_add,add_mul]
  map_smul' _ _ := by rw [mul_smul_comm,smul_mul_assoc];rfl

theorem pull_injective {W : Mat r} (hd : W.det ≠ 0) : Injective (pull W) := by
  intro X Y h
  have he := congrArg (fun Z => W * Z * W⁻¹) h
  change W * (W⁻¹ * X * W) * W⁻¹ = W * (W⁻¹ * Y * W) * W⁻¹ at he
  simpa only [mul_assoc,W.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd),mul_one,
    W.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hd)] using he

theorem deriv_pull {z : ℂ} (hu : Fundamental A U z) (hf : SolvesAt A B F z) :
    HasDerivAt (fun v => pull (U v) (F v)) (pull (U z) (B z)) z := by
  apply (((inverse_derivative hu.2 hu.1).fun_mul hf).fun_mul hu.2).congr_deriv
  change _ = (U z)⁻¹ * B z * U z
  simp only [mul_assoc,neg_mul,mul_sub,mul_add,add_mul,sub_mul,
    (U z).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hu.1),mul_one]
  abel

def integrand (U B : ℂ → Mat r) (a b : ℂ) (s : ℝ) : Mat r :=
  (b-a) • pull (U (path a b s)) (B (path a b s))

def moment (U B : ℂ → Mat r) (a b : ℂ) : Mat r :=
  ∫ s in (0:ℝ)..1, integrand U B a b s

local instance : ENormedAddMonoid (Mat r) := NormedAddGroup.toENormedAddMonoid

theorem integrable {a b : ℂ}
    (hu : ∀ s ∈ Icc (0:ℝ) 1, Fundamental A U (path a b s))
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ContinuousAt B (path a b s)) :
    IntervalIntegrable (integrand U B a b) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro s hs
  have h := hu s hs
  have hh := (((inverse_derivative h.2 h.1).continuousAt.mul (hb s hs)).mul h.2.continuousAt)
  exact (continuousAt_const.smul (hh.comp_of_eq (deriv_path a b s).continuousAt rfl)).continuousWithinAt

theorem moment_eq {a b : ℂ}
    (hu : ∀ s ∈ Icc (0:ℝ) 1, Fundamental A U (path a b s))
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ContinuousAt B (path a b s))
    (hf : ∀ s ∈ Icc (0:ℝ) 1, SolvesAt A B F (path a b s)) :
    moment U B a b = pull (U b) (F b) - pull (U a) (F a) := by
  have hd (s : ℝ) (hs : s ∈ uIcc 0 1) :
      HasDerivAt (fun t : ℝ => pull (U (path a b t)) (F (path a b t))) (integrand U B a b s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have he := deriv_pull (hu s hs) (hf s hs)
    exact (he.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq s (deriv_path a b s) rfl
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (integrable hu hb)
  simpa [moment,path] using he

end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
