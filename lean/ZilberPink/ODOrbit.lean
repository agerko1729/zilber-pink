import ZilberPink.ODPower
import ZilberPink.ODCone

/-!
# An invertible change of basis from equations in all degrees

Membership in both directions implies that the two orbit
cones satisfy the same equations. Specialization with both
determinants nonzero gives an actual projective equivalence.
-/

namespace ZilberPink.OrbitDescent

open MvPolynomial

variable {ι α β : Type} [Fintype ι] [Fintype α] [DecidableEq α]

def LineMoves (x y : Copies ι α β) (A : Matrix ι ι ℂ) : Prop :=
  ∃ t : ℂ, t ≠ 0 ∧ act A x = t • y

theorem cone_of_span {x y : Copies ι α β}
    (h : ∀ m, repeated m y ∈ orbitSpan (repeated m x)) {p : MvPolynomial (β × (α → ι)) ℂ}
    (hx : coneEquations (orbitPoly x) p) : coneEquations (orbitPoly y) p := by
  intro v t
  refine eval_of_powers (fun m => mem_powers (h m) v) p ?_ t
  rintro _ ⟨u, rfl⟩
  exact hx u

theorem exists_move_of_span [DecidableEq ι] {x y : Copies ι α β}
    (h : ∀ m, repeated m y ∈ orbitSpan (repeated m x))
    (h' : ∀ m, repeated m x ∈ orbitSpan (repeated m y)) :
    ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ LineMoves x y A := by
  have hd : ∃ a, eval a (parameter ι).det ≠ 0 := by
    refine ⟨fun i => (1 : Matrix ι ι ℂ) i.1 i.2, ?_⟩
    rw [eval_det]
    change (1 : Matrix ι ι ℂ).det ≠ 0
    simp
  obtain ⟨u, v, t, hu, hv, ht, he⟩ := cone_meet (orbitPoly x) (orbitPoly y)
    (fun _ => ⟨cone_of_span h, cone_of_span h'⟩) _ hd
  let A := Matrix.of fun i j => u (i, j)
  let B := Matrix.of fun i j => v (i, j)
  rw [eval_det] at hu hv
  rw [values_orbitPoly, values_orbitPoly] at he
  have hh : act A x = t • act B y := funext fun i => funext fun j => congrFun he (i, j)
  have hb : IsUnit B.det := isUnit_iff_ne_zero.mpr hv
  refine ⟨B⁻¹ * A, ?_, t, ht, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero (B.isUnit_nonsing_inv_det hb).ne_zero hu
  rw [act_mul, hh, map_smul, ← act_mul, B.nonsing_inv_mul hb, act_one]

end ZilberPink.OrbitDescent
