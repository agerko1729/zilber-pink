import ZilberPink.ODLineModel

/-!
# Stabilizing the projective coordinates under field automorphisms
-/

namespace ZilberPink.OrbitDescent

open Set

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {x : Copies ι α β}

theorem AlgebraicLine.fixed (h : AlgebraicLine x) (σ : ArithmeticAut) :
    LineMoves x (conjugate σ x) (1 : Matrix ι ι ℂ) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨σ s / s, div_ne_zero ((map_ne_zero σ).mpr hs) hs, ?_⟩
  rw [act_one]
  ext i j
  change x i j = σ s / s * σ (x i j)
  rw [div_mul_eq_mul_div, eq_div_iff hs, ← map_mul, σ.fix (h i j), mul_comm]

theorem algebraicLine_of_fixed (hx : x ≠ 0) (h : ∀ σ : ArithmeticAut, LineMoves x (conjugate σ x) 1) :
    AlgebraicLine x := by
  have hn : ∃ i j, x i j ≠ 0 := by
    by_contra! hh
    exact hx (funext fun i => funext (hh i))
  obtain ⟨i, j, hij⟩ := hn
  refine ⟨(x i j)⁻¹, inv_ne_zero hij, fun a b => ?_⟩
  let r := (x i j)⁻¹ * x a b
  apply algebraic_of_finite_orbit
  refine (finite_singleton r).subset ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨s, hs, he⟩ := h σ
  rw [act_one] at he
  have hh (u v) : s * σ (x u v) = x u v := (congrFun (congrFun he u) v).symm
  change σ ((x i j)⁻¹ * x a b) = (x i j)⁻¹ * x a b
  rw [map_mul, map_inv₀, inv_mul_eq_div, inv_mul_eq_div, ← mul_div_mul_left _ _ hs, hh, hh]

end ZilberPink.OrbitDescent
