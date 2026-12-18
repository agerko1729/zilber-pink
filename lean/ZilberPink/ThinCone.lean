import Mathlib.Algebra.MvPolynomial.Funext
import ZilberPink.ConeResidual
import ZilberPink.ConstructibleDirections
import ZilberPink.WeierstrassCoordinates

/-!
# A homogeneous equation for a thin conic set

Project along a direction of finite order. After removing the
zeros of a homogeneous equation the projected set has empty
interior. Pull back an equation of this projection and multiply
the two polynomials.
-/

namespace ZilberPink.Coordinates.Cone

open ComplexGerms Set MvPolynomial

private theorem thin_one {S : Set (Vec 1)} (hs : ∀ x ∈ S, ∀ a : ℂ, a ≠ 0 → a • x ∈ S)
    (he : interior S = ∅) : ∀ x ∈ S, x 0 = 0 := by
  intro x hx
  by_contra hn
  let U := {y : Vec 1 | y 0 ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (continuous_apply 0) continuous_const
  have hU : U ⊆ S := by
    intro y hy
    have h : (y 0 / x 0) • x = y := by
      funext i
      rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hn]
    rw [← h]
    exact hs x hx _ (div_ne_zero hy hn)
  have hm : x ∈ interior S := interior_maximal hU ho hn
  rw [he] at hm
  exact hm

/-- Pull back an equation of the projected remainder. Surjectivity
of the projection ensures that this factor is nonzero. -/
private theorem combine_equations {d : ℕ} {S : Set (Vec (d + 1))}
    (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1))
    {p : MvPolynomial (Fin (d + 1)) ℂ} {q : MvPolynomial (Fin d) ℂ} {m n : ℕ}
    (hp : p ≠ 0) (hd : ∀ x (a : ℂ), a ≠ 0 → eval (a • x) p = a ^ m * eval x p)
    (hq : q ≠ 0) (hq' : ∀ y (a : ℂ), a ≠ 0 → eval (a • y) q = a ^ n * eval y q)
    (hz : ∀ y ∈ projection e {x ∈ S | eval x p ≠ 0}, eval y q = 0) :
    ∃ (f : MvPolynomial (Fin (d + 1)) ℂ) (N : ℕ), f ≠ 0 ∧
      (∀ x (a : ℂ), a ≠ 0 → eval (a • x) f = a ^ N * eval x f) ∧ ∀ x ∈ S, eval x f = 0 := by
  let L := (LinearMap.fst ℂ (Vec d) ℂ).comp e.symm.toLinearEquiv.toLinearMap
  obtain ⟨r, hr⟩ := linear_pullback L q
  have hn : r ≠ 0 := by
    intro hn
    apply hq
    apply MvPolynomial.funext
    intro y
    have h := hr (e (y, 0))
    change eval (e (y, 0)) r = eval (e.symm (e (y, 0))).1 q at h
    simpa only [hn, map_zero, e.symm_apply_apply] using h.symm
  refine ⟨p * r, m + n, mul_ne_zero hp hn, ?_, ?_⟩
  · intro x a ha
    rw [map_mul, map_mul, hd _ _ ha, hr, hr, map_smul, hq' _ _ ha, pow_add]
    ring
  · intro x hx
    rw [map_mul]
    by_cases he : eval x p = 0
    · rw [he, zero_mul]
    have ht : L x ∈ projection e {v ∈ S | eval v p ≠ 0} := by
      refine ⟨(e.symm x).2, ?_⟩
      change e (e.symm x) ∈ {v ∈ S | eval v p ≠ 0}
      rw [e.apply_symm_apply]
      exact ⟨hx, he⟩
    rw [hr, hz _ ht, mul_zero]

private theorem vertical_coordinates {d : ℕ} {S : Set (Vec (d + 1))}
    (hc : ∀ x ≠ 0, ConstructibleAt S x) (he : interior S = ∅) :
    ∃ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1), e (0, 1) ∉ closure S ∧
      ∀ x ≠ 0, ∀ w, Weierstrass.Vertical (e ⁻¹' S) x w := by
  obtain ⟨v, hv, hvo, hg⟩ := exists_direction_of_constructible he hc
  obtain ⟨e, hk⟩ := Weierstrass.coordinates_of_direction hv
  refine ⟨e, by simpa only [hk, one_smul] using hvo, fun x hx w => ?_⟩
  have hn : e (x, w) ≠ 0 := fun h => hx (congrArg Prod.fst (e.map_eq_zero_iff.mp h))
  obtain ⟨f, hf, hzero, ht⟩ := hg _ hn
  have hshift (z : ℂ) : e (x, w + z) = e (x, w) + z • v := by
    rw [← hk z, ← map_add]
    simp
  refine ⟨f ∘ e, hf.comp (e.toContinuousLinearMap.analyticAt _), ?_,
    (e.continuous.tendsto (x, w)).eventually hzero⟩
  simpa only [Function.comp_apply, hshift] using ht.ne

/-- A scalar-invariant set with empty interior and constructible
germs off the origin lies in the zeros of a nonzero homogeneous
polynomial. -/
theorem exists_polynomial_of_constructible {n : ℕ} {S : Set (Vec n)}
    (hs : ∀ x ∈ S, ∀ a : ℂ, a ≠ 0 → a • x ∈ S)
    (hc : ∀ x ≠ 0, ConstructibleAt S x) (he : interior S = ∅) :
    ∃ (p : MvPolynomial (Fin n) ℂ) (N : ℕ), p ≠ 0 ∧
      (∀ x (a : ℂ), a ≠ 0 → eval (a • x) p = a ^ N * eval x p) ∧ ∀ x ∈ S, eval x p = 0 := by
  induction n with
  | zero =>
    refine ⟨1, 0, one_ne_zero, by simp, fun x hx => ?_⟩
    have hU : univ ⊆ S := fun y _ => (Subsingleton.elim x y) ▸ hx
    have hm := interior_maximal hU isOpen_univ (mem_univ x)
    rw [he] at hm
    exact hm.elim
  | succ d ih =>
    by_cases hd : d = 0
    · subst d
      refine ⟨X 0, 1, X_ne_zero _, ?_, ?_⟩
      · intro x a _
        simp only [eval_X, Pi.smul_apply, smul_eq_mul, pow_one]
      · intro x hx
        rw [eval_X, thin_one hs he x hx]
    obtain ⟨e, hout, hv⟩ := vertical_coordinates hc he
    obtain ⟨p, m, hp, hh, _, hr, hc', he'⟩ :=
      exists_residual (Nat.pos_of_ne_zero hd) e hs hc hout hv
    obtain ⟨q, k, hq, hq', hz⟩ := ih hr hc' he'
    exact combine_equations e hp hh hq hq' hz

end ZilberPink.Coordinates.Cone
