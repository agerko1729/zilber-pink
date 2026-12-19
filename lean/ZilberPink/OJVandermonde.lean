import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverse interpolation of a holomorphic germ

The nodes are distinct complex numbers. The matrix uses the
scale u while the function is sampled at scale s.
-/

namespace ZilberPink.OrbitDescent.Jet

open Matrix Filter
open scoped Topology

noncomputable section

variable {l : ℕ} {a : Fin l → ℂ} {f : ℂ → ℂ}

def coeff (f : ℂ → ℂ) (j : ℕ) : ℂ := iteratedDeriv j f 0 / j.factorial

def nodes (a : Fin l → ℂ) (u : ℂ) : Matrix (Fin l) (Fin l) ℂ :=
  vandermonde (fun i => a i * u)

theorem nodes_apply (a : Fin l → ℂ) (u : ℂ) (i j : Fin l) :
    nodes a u i j = (a i)^j.val * u^j.val := mul_pow ..

theorem det_nodes (ha : Function.Injective a) {u : ℂ} (hu : u ≠ 0) :
    IsUnit (nodes a u).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr fun _ _ h =>
    ha (mul_right_cancel₀ hu h))

theorem inverse_nodes_mulVec (ha : Function.Injective a) {u : ℂ} (hu : u ≠ 0)
    (b : Fin l → ℂ) (j : Fin l) :
    (nodes a u)⁻¹.mulVec b j = (vandermonde a)⁻¹.mulVec b j / u^j.val := by
  let v := (vandermonde a)⁻¹.mulVec b
  let w := fun j : Fin l => v j / u^j.val
  have h : (nodes a u).mulVec w = (vandermonde a).mulVec v := by
    ext i
    simp only [mulVec, dotProduct, nodes_apply, vandermonde_apply, w]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hu)]
  have hb : (nodes a u).mulVec w = b := by
    rw [h, show v = (vandermonde a)⁻¹.mulVec b from rfl, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha)), one_mulVec]
  change (nodes a u)⁻¹.mulVec b j = w j
  rw [← hb, mulVec_mulVec, nonsing_inv_mul _ (det_nodes ha hu), one_mulVec]

def interpolate (a : Fin l → ℂ) (u s : ℂ) (f : ℂ → ℂ) : Fin l → ℂ :=
  (nodes a u)⁻¹.mulVec fun i => f (a i * s)

/-- An analytic remainder, with the precise power of s for each row. -/
theorem interpolate_remainder (ha : Function.Injective a) (hf : AnalyticAt ℂ f 0) (j : Fin l) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ (s u : ℂ), u ≠ 0 →
      interpolate a u s f j = (s/u)^j.val * (coeff f j + s^(l-j.val) * R s) := by
  obtain ⟨F, hF, he⟩ := hf.exists_eq_sum_add_pow_mul l
  let V := vandermonde a
  let C := fun (s : ℂ) (i : Fin l) => s^i.val * coeff f i
  let W := fun (s : ℂ) (i : Fin l) => (a i)^l * F (a i * s)
  let R := fun s => V⁻¹.mulVec (W s) j
  have hR : AnalyticAt ℂ R 0 := by
    unfold R mulVec dotProduct W
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    have h : AnalyticAt ℂ (fun s : ℂ => a i * s) 0 := analyticAt_const.mul analyticAt_id
    exact analyticAt_const.mul (analyticAt_const.mul (hF.comp_of_eq h (mul_zero _)))
  refine ⟨R, hR, fun s u hu => ?_⟩
  have hx : (fun i => f (a i * s)) = V.mulVec (C s) + s^l • W s := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, V, mulVec, dotProduct, vandermonde_apply, C, W]
    rw [he, ← Fin.sum_univ_eq_sum_range]
    simp only [smul_eq_mul, mul_pow, coeff]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  have hv : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha)
  rw [interpolate, inverse_nodes_mulVec ha hu, hx]
  change V⁻¹.mulVec (V.mulVec (C s) + s^l • W s) j / u^j.val = _
  rw [mulVec_add, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hv, one_mulVec]
  change (s^j.val * coeff f j + s^l * R s) / u^j.val = _
  have hp : s^l = s^j.val * s^(l-j.val) := by rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
  rw [hp, div_pow]
  ring

def Scale (u : ℂ → ℂ) : Prop := Tendsto (fun s => u s / s) (𝓝[≠] 0) (𝓝 1)

theorem Scale.eventually_ne_zero {u : ℂ → ℂ} (h : Scale u) : ∀ᶠ s in 𝓝[≠] 0, u s ≠ 0 := by
  filter_upwards [h.eventually (eventually_ne_nhds one_ne_zero)] with s hs hu
  exact hs (by simp [hu])

theorem tendsto_interpolate (ha : Function.Injective a) (hf : AnalyticAt ℂ f 0)
    {u : ℂ → ℂ} (hu : Scale u) (j : Fin l) :
    Tendsto (fun s => interpolate a (u s) s f j) (𝓝[≠] 0) (𝓝 (coeff f j)) := by
  obtain ⟨R, hR, he⟩ := interpolate_remainder ha hf j
  have ht : Tendsto (fun s => s / u s) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [inv_div, inv_one] using hu.inv₀ one_ne_zero
  have hh : ContinuousAt (fun s => coeff f j + s^(l-j.val) * R s) 0 :=
    continuousAt_const.add ((continuousAt_id.pow _).mul hR.continuousAt)
  have hp : l - j.val ≠ 0 := by omega
  have hv := (ht.pow j.val).mul (hh.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [zero_pow hp, zero_mul, add_zero, one_pow, one_mul] at hv
  exact hv.congr' (hu.eventually_ne_zero.mono fun s hs => (he s (u s) hs).symm)

end
end ZilberPink.OrbitDescent.Jet
