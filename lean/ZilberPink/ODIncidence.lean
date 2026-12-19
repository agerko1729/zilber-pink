import ZilberPink.ODOrbit
import ZilberPink.ODNoether

/-!
# Closed line conditions on the space of invertible matrices
-/

namespace ZilberPink.OrbitDescent

open Set MvPolynomial

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (x y : Copies ι α β)

theorem act_ne_zero (A : Matrix ι ι ℂ) (ha : A.det ≠ 0) (hx : x ≠ 0) : act A x ≠ 0 := by
  intro hz
  have h := congrArg (act A⁻¹) hz
  rw [← act_mul, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ha), act_one, map_zero] at h
  exact hx h

noncomputable def lineTests : Set (MvPolynomial (ι × ι) ℂ) :=
  {q | ∃ i j, q = orbitPoly x i * C (Function.uncurry y j) - orbitPoly x j * C (Function.uncurry y i)}

theorem lineMoves_iff (u : ι × ι → ℂ) (hd : eval u (parameter ι).det ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    LineMoves x y (Matrix.of fun i j => u (i, j)) ↔ ∀ p ∈ lineTests x y, eval u p = 0 := by
  let A := Matrix.of fun i j => u (i, j)
  have he (i) : eval u (orbitPoly x i) = act A x i.1 i.2 := congrFun (values_orbitPoly x u) i
  constructor
  · rintro ⟨t, _, ht⟩ _ ⟨i, j, rfl⟩
    change act A x = _ at ht
    simp only [map_sub, map_mul, eval_C, he, ht, Pi.smul_apply, smul_eq_mul, Function.uncurry]
    ring
  intro h
  have ha : A.det ≠ 0 := by rwa [eval_det] at hd
  have hh (i j : β × (α → ι)) : act A x i.1 i.2 * y j.1 j.2 = act A x j.1 j.2 * y i.1 i.2 := by
    have h' := h _ ⟨i, j, rfl⟩
    rw [map_sub, map_mul, map_mul, eval_C, eval_C, he, he, sub_eq_zero] at h'
    exact h'
  have hgood : ∃ i j, y i j ≠ 0 := by
    by_contra! hn
    exact hy (funext fun i => funext (hn i))
  obtain ⟨i, j, hn⟩ := hgood
  let t := act A x i j / y i j
  have ht : act A x = t • y := by
    ext k l
    change act A x k l = (act A x i j / y i j) * y k l
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    exact hh (k, l) (i, j)
  refine ⟨t, fun h => act_ne_zero x A ha hx ?_, ht⟩
  rw [ht, h, zero_smul]

theorem simultaneous_lines {J : Type} {μ ν : J → Type} [∀ j, Fintype (μ j)] [∀ j, DecidableEq (μ j)]
    (U W : ∀ j, Copies ι (μ j) (ν j)) (hu : ∀ j, U j ≠ 0) (hw : ∀ j, W j ≠ 0)
    (h : ∀ s : Finset J, ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ ∀ j ∈ s, LineMoves (U j) (W j) A) :
    ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ ∀ j, LineMoves (U j) (W j) A := by
  obtain ⟨u, hd, he⟩ := simultaneous (fun j => lineTests (U j) (W j))
    (fun a => eval a (parameter ι).det ≠ 0) (by
      intro s
      obtain ⟨A, ha, hA⟩ := h s
      let a := fun i : ι × ι => A i.1 i.2
      have hd : eval a (parameter ι).det ≠ 0 := by rw [eval_det]; exact ha
      exact ⟨a, hd, fun j hj => (lineMoves_iff _ _ a hd (hu j) (hw j)).mp (hA j hj)⟩)
  exact ⟨_, (eval_det u) ▸ hd, fun j => (lineMoves_iff _ _ u hd (hu j) (hw j)).mpr (he j)⟩

end ZilberPink.OrbitDescent
