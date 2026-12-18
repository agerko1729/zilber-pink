import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating finitely many torus weights

On a finite interval of weights, a linear combination of torus
evaluations is the indicator of the negative weights. The evaluation
points and coefficients depend on the interval alone.
-/

namespace ZilberPink.Coordinates

private def node (t : ℝ) : ℂ := ⟨1, t⟩

private theorem node_ne (t : ℝ) : node t ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  exact one_ne_zero this

private theorem ratio_injective : Function.Injective (fun t => node t / star (node t)) := by
  intro u v he
  have hu : star (node u) ≠ 0 := by simpa using node_ne u
  have hv : star (node v) ≠ 0 := by simpa using node_ne v
  have h := congrArg Complex.im ((div_eq_div_iff hu hv).mp he)
  simp [node, Complex.mul_im] at h
  linarith

/-- Negative adjoint weights detect the entries below a filtration.
Use distinct ratios as nodes of a transposed Vandermonde matrix. -/
theorem torus_interpolation (b : ℕ) :
    ∃ n, ∃ z c : Fin n → ℂ, (∀ k, z k ≠ 0) ∧
      ∀ d : ℤ, -(b : ℤ) ≤ d → d ≤ b →
        ∑ k, c k * (z k / star (z k)) ^ d = if d < 0 then 1 else 0 := by
  let n := 2 * b + 1
  let z : Fin n → ℂ := fun k => node k.val
  let t : Fin n → ℂ := fun k => z k / star (z k)
  have ht (k : Fin n) : t k ≠ 0 := div_ne_zero (node_ne _) (by simpa [z] using node_ne k.val)
  have hi : Function.Injective t := by
    intro j k he
    have h : (j.val : ℝ) = k.val := ratio_injective he
    exact Fin.ext (Nat.cast_injective h)
  let M := (Matrix.vandermonde t).transpose
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
    rw [show M.det = (Matrix.vandermonde t).det from Matrix.det_transpose _]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  let e : Fin n → ℂ := fun j => if j.val < b then 1 else 0
  let v := M⁻¹.mulVec e
  have he : M.mulVec v = e := by
    unfold v
    rw [Matrix.mulVec_mulVec, M.mul_nonsing_inv hu, Matrix.one_mulVec]
  refine ⟨n, z, fun k => v k * t k ^ b, fun k => node_ne _, ?_⟩
  intro d hlo hhi
  let j : Fin n := ⟨(b + d).toNat, by dsimp [n]; omega⟩
  have hj : (j.val : ℤ) = b + d := by dsimp only [j]; omega
  calc
    (∑ k, v k * t k ^ b * t k ^ d) = ∑ k, t k ^ j.val * v k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← zpow_natCast, ← zpow_natCast, hj, zpow_add₀ (ht k)]
      ring
    _ = e j := congrFun he j
    _ = _ := by
      unfold e
      have h : (j.val < b) = (d < 0) := propext (by omega)
      simp only [h]

end ZilberPink.Coordinates
