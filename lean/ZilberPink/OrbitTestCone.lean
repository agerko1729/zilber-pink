import ZilberPink.OrbitTestDegree
import ZilberPink.OWDescent

/-! A uniform number of tensor powers detects equality of projective
orbits within each fixed tensor format. -/

namespace ZilberPink.OrbitDescent

open Set MvPolynomial
noncomputable section

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

theorem move_of_cones {x y : Copies ι α β}
    (h : ∀ p, coneEquations (orbitPoly x) p ↔ coneEquations (orbitPoly y) p) :
    ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ LineMoves x y A := by
  have hd : ∃ a, eval a (parameter ι).det ≠ 0 := by
    refine ⟨fun i => (1 : Matrix ι ι ℂ) i.1 i.2, ?_⟩
    rw [eval_det]
    change (1 : Matrix ι ι ℂ).det ≠ 0
    simp
  obtain ⟨u, v, t, hu, hv, ht, he⟩ := cone_meet (orbitPoly x) (orbitPoly y)
    h _ hd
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

variable (ι α β) [Fintype β]

theorem exists_span_bound :
    ∃ N : ℕ, ∀ x y : Copies ι α β,
      (∀ m ≤ N, repeated m y ∈ orbitSpan (repeated m x)) →
      (∀ m ≤ N, repeated m x ∈ orbitSpan (repeated m y)) →
      ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ LineMoves x y A := by
  obtain ⟨N,hN⟩ := Elimination.uniform_polynomial_image (Option (ι×ι)) (β × (α → ι)) (1+Fintype.card α)
  have he (x y : Copies ι α β) (h : ∀ m ≤ N, repeated m y ∈ orbitSpan (repeated m x))
      (p : MvPolynomial (β × (α → ι)) ℂ) (hp : coneEquations (orbitPoly x) p) :
      coneEquations (orbitPoly y) p := by
    intro v t
    have hk := hN (scaled (orbitPoly x)) (degree_scaled_orbitPoly x) (t • values (orbitPoly y) v)
    have hmem := hk.mpr (by
      intro q hq heq
      refine eval_of_low_powers q (fun m hm => mem_powers (h m (hm.trans hq)) v) ?_ t
      rintro _ ⟨u,rfl⟩
      exact (coneEquations_iff _ q).mpr heq u)
    apply hmem p
    rintro _ ⟨u,rfl⟩
    exact (coneEquations_iff _ p).mp hp u
  exact ⟨N,fun x y h k => move_of_cones fun p => ⟨he x y h p,he y x k p⟩⟩

theorem exists_power_bound :
    ∃ N : ℕ, ∀ x : Copies ι α β, (∀ m ≤ N, AlgebraicRatios (repeated m x)) ↔
      (∀ m, AlgebraicRatios (repeated m x)) := by
  obtain ⟨N,hN⟩ := exists_span_bound ι α β
  refine ⟨N,fun x => ⟨fun hx => (algebraicRatios_repeated_iff_move x).mpr ?_,fun h m _ => h m⟩⟩
  intro σ
  apply hN
  · intro m hm
    rw [repeated_conjugate]
    exact (hx m hm).mem_span_power σ
  intro m hm
  rw [repeated_conjugate]
  exact (hx m hm).mem_span_conjugate_power σ

end
end ZilberPink.OrbitDescent
