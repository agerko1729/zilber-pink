import ZilberPink.Energy.Mass
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Consequences of the variation identities in §3.1

These are the curvature sign in matrix coordinates, the factor of two
from the Hilbert-space pairing, the classical flux bound in a smooth
chart, and passage of reciprocal submean inequalities to the limit.
Existence, variation of the minimizer, and the distributional extension
of the flux inequality require additional analysis.
-/

namespace ZilberPink.Energy

open Filter MeasureTheory
open scoped Topology Matrix ComplexOrder

/-- In the Cartan coordinates of §3.1 the curvature pairing equals the
trace of the commutator times its adjoint. Complex nonnegativity means
that the imaginary part vanishes and the real part is nonnegative. -/
theorem bracket_sign {r : ℕ} (X Y : Matrix (Fin r) (Fin r) ℂ) :
    let Z := X * Y - Y * X
    Matrix.trace ((Xᴴ * Z - Z * Xᴴ) * Yᴴ) = Matrix.trace (Z * Zᴴ) ∧
      0 ≤ Matrix.trace (Z * Zᴴ) := by
  let Z := X * Y - Y * X
  have hz : Zᴴ = Yᴴ * Xᴴ - Xᴴ * Yᴴ := by simp [Z]
  refine ⟨?_, (Matrix.posSemidef_self_mul_conjTranspose Z).trace_nonneg⟩
  change Matrix.trace ((Xᴴ * Z - Z * Xᴴ) * Yᴴ) = Matrix.trace (Z * Zᴴ)
  rw [hz]
  clear_value Z
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc,
    Matrix.trace_mul_comm Xᴴ, mul_assoc, mul_assoc]

/-- If the first and second variation identities hold in the Hermitian
space, Cauchy–Schwarz gives the required factor `2`. Mathlib uses a
conjugate-linear first argument. -/
theorem variation_inequality {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u Z : V) {E Etb I : ℝ} {Et : ℂ}
    (hE : E = ‖u‖ ^ 2) (hEt : inner ℂ u Z = -Et) (hI : 0 ≤ I)
    (hEtb : Etb / 2 = ‖Z‖ ^ 2 + I) :
    2 * ‖Et‖ ^ 2 ≤ E * Etb := by
  have hs := norm_inner_le_norm (𝕜 := ℂ) u Z
  rw [hEt, norm_neg] at hs
  have h : ‖Et‖ ^ 2 ≤ (‖u‖ * ‖Z‖) ^ 2 := by gcongr
  calc
    _ ≤ 2 * (‖u‖ * ‖Z‖) ^ 2 := by gcongr
    _ = ‖u‖ ^ 2 * (2 * ‖Z‖ ^ 2) := by ring
    _ ≤ E * Etb := by rw [hE]; gcongr; linarith

/-- At `a = 0` this is the negative reciprocal. At `a = 1` it is
`E/(1+E)` for positive `E`. -/
noncomputable def shifted (a : ℝ) (E : ℝ → ℝ) (x : ℝ) : ℝ := a - (a + E x)⁻¹

theorem shifted_one (E : ℝ → ℝ) {x : ℝ} (h : 0 < E x) :
    shifted 1 E x = E x / (1 + E x) := by
  unfold shifted
  field_simp
  ring

theorem deriv_shifted {E : ℝ → ℝ} {a x : ℝ}
    (hd : DifferentiableAt ℝ E x) (hne : a + E x ≠ 0) :
    deriv (shifted a E) x = deriv E x / (a + E x) ^ 2 := by
  have h := (((hd.hasDerivAt.const_add a).fun_inv hne).const_sub a).deriv
  simp only [neg_div, neg_neg] at h
  exact h

/-- Directional second derivative of the scalar transforms. -/
theorem deriv_deriv_shifted {E : ℝ → ℝ} {a x : ℝ}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ E y) (hd' : DifferentiableAt ℝ (deriv E) x)
    (hne : a + E x ≠ 0) :
    deriv (deriv (shifted a E)) x =
      ((a + E x) * deriv (deriv E) x - 2 * (deriv E x) ^ 2) / (a + E x) ^ 3 := by
  have hx := (hd.self_of_nhds.hasDerivAt.const_add a)
  have he : deriv (shifted a E) =ᶠ[𝓝 x] fun y => deriv E y / (a + E y) ^ 2 := by
    filter_upwards [hd, hx.continuousAt.eventually_ne hne] with y hy hn
    exact deriv_shifted hy hn
  rw [he.deriv_eq, (hd'.hasDerivAt.fun_div (hx.fun_pow 2) (pow_ne_zero _ hne)).deriv]
  field_simp
  ring

/-- Classical version of (energy-flux) for the two coordinate slices
through a point. `hsub` is nonnegativity of the reciprocal Laplacian.
This theorem does not assert its extension to measures. -/
theorem smooth_flux (f g : ℝ → ℝ) (x y E : ℝ)
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ (deriv f) x)
    (hg : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z) (hg' : DifferentiableAt ℝ (deriv g) y)
    (hE : 0 < E) (hfx : f x = E) (hgy : g y = E)
    (hsub : 0 ≤ deriv (deriv (shifted 0 f)) x + deriv (deriv (shifted 0 g)) y) :
    flux E * ((deriv (fun z => Real.log (f z)) x) ^ 2 +
      (deriv (fun z => Real.log (g z)) y) ^ 2) ≤
        deriv (deriv (shifted 1 f)) x + deriv (deriv (shifted 1 g)) y := by
  have hfx' : 0 < f x := hfx.symm ▸ hE
  have hgy' : 0 < g y := hgy.symm ▸ hE
  rw [deriv_deriv_shifted hf hf' (by positivity), deriv_deriv_shifted hg hg' (by positivity),
    hfx, hgy, zero_add] at hsub
  rw [deriv_deriv_shifted hf hf' (by positivity), deriv_deriv_shifted hg hg' (by positivity),
    (hf.self_of_nhds.hasDerivAt.log hfx'.ne').deriv,
    (hg.self_of_nhds.hasDerivAt.log hgy'.ne').deriv, hfx, hgy, flux]
  field_simp at hsub ⊢
  rw [zero_mul] at hsub
  nlinarith [mul_nonneg hE.le hsub]

/-- Join the variation identities to the classical flux estimate. In
real coordinates `Eₜ` has components `Eₓ/2` and `-Eᵧ/2`, and the mixed
derivative is a quarter of the Laplacian. -/
theorem smooth_flux_of_variation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u Z : V) (f g : ℝ → ℝ) (x y E I : ℝ)
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ (deriv f) x)
    (hg : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z) (hg' : DifferentiableAt ℝ (deriv g) y)
    (hpos : 0 < E) (hfx : f x = E) (hgy : g y = E)
    (hE : E = ‖u‖ ^ 2) (hEt : inner ℂ u Z = -Complex.mk (deriv f x / 2) (-deriv g y / 2))
    (hI : 0 ≤ I) (hEtb : (deriv (deriv f) x + deriv (deriv g) y) / 4 / 2 = ‖Z‖ ^ 2 + I) :
    0 ≤ deriv (deriv (shifted 0 f)) x + deriv (deriv (shifted 0 g)) y ∧
      flux E * ((deriv (fun z => Real.log (f z)) x) ^ 2 +
        (deriv (fun z => Real.log (g z)) y) ^ 2) ≤
          deriv (deriv (shifted 1 f)) x + deriv (deriv (shifted 1 g)) y := by
  have h := variation_inequality u Z hE hEt hI hEtb
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  change 2 * (deriv f x / 2 * (deriv f x / 2) + (-deriv g y / 2) * (-deriv g y / 2)) ≤
    E * ((deriv (deriv f) x + deriv (deriv g) y) / 4) at h
  have hsub : 0 ≤ deriv (deriv (shifted 0 f)) x + deriv (deriv (shifted 0 g)) y := by
    have hfx' : 0 < f x := hfx.symm ▸ hpos
    have hgy' : 0 < g y := hgy.symm ▸ hpos
    rw [deriv_deriv_shifted hf hf' (by positivity), deriv_deriv_shifted hg hg' (by positivity),
      hfx, hgy, zero_add, ← add_div]
    exact div_nonneg (by nlinarith only [h]) (by positivity)
  exact ⟨hsub, smooth_flux f g x y E hf hf' hg hg' hpos hfx hgy hsub⟩

/-- Fatou's lemma passes the reciprocal submean inequality to the
pointwise limit. The functions here are the *positive* reciprocals,
so the inequality points towards their center values. The measure can
be normalized arclength on any fixed circle. -/
theorem reciprocal_submean_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : ℕ → Ω → ℝ) (f : Ω → ℝ) (center : ℕ → ℝ) (a : ℝ)
    (hv : ∀ n, Integrable (v n) μ) (hf : Integrable f μ)
    (hn : ∀ n x, 0 ≤ v n x) (hf' : ∀ x, 0 ≤ f x) (ha : 0 ≤ a)
    (hlim : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x)))
    (hc : Tendsto center atTop (𝓝 a))
    (hmean : ∀ᶠ n in atTop, (∫ x, v n x ∂μ) ≤ center n) :
    (∫ x, f x ∂μ) ≤ a := by
  apply (ENNReal.ofReal_le_ofReal_iff ha).1
  rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf')]
  calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (v n x)) atTop ∂μ := by
      congr 1
      funext x
      exact (ENNReal.tendsto_ofReal (hlim x)).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (v n x) ∂μ) atTop :=
      lintegral_liminf_le' (fun n => (hv n).aemeasurable.ennreal_ofReal)
    _ ≤ liminf (fun n => ENNReal.ofReal (center n)) atTop := by
      refine liminf_le_liminf ?_
      filter_upwards [hmean] with n h
      rw [← ofReal_integral_eq_lintegral_ofReal (hv n) (Eventually.of_forall (hn n))]
      exact ENNReal.ofReal_le_ofReal h
    _ = _ := (ENNReal.tendsto_ofReal hc).liminf_eq

end ZilberPink.Energy
