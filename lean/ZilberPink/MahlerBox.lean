import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.MahlerMeasure
import ZilberPink.HeightBox

/-!
# Explicit bounds for integer equations of algebraic coefficients

Mathlib's `Polynomial.norm_coeff_le_choose_mul_mahlerMeasure`
bounds each coefficient by a binomial coefficient times the
Mahler measure. A degree bound `d` and measure bound `2 ^ h`
therefore suffice for the finite scalar set of index `d + h`.

Alternatively one can bound the leading coefficient and every
complex root of the defining integer equation. The product formula
for Mahler measure counts roots with multiplicity.
-/

namespace ZilberPink.HeightBox

variable {d h D : ℕ} {p : Polynomial ℤ} {x : ℂ}
variable {I : Type} {f : MvPolynomial I ℂ}

theorem mem_equations_of_mahlerMeasure (hp : p ≠ 0) (hd : p.natDegree ≤ d)
    (hm : (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ h) : p ∈ equations (d + h) := by
  refine ⟨hp, hd.trans (Nat.le_add_right d h), fun i => ?_⟩
  let q := p.map (Int.castRingHom ℂ)
  have hq : q.natDegree ≤ d := Polynomial.natDegree_map_le.trans hd
  have hn : ((p.coeff i).natAbs : ℝ) = ‖q.coeff i‖ := by
    rw [show q = p.map (Int.castRingHom ℂ) from rfl, Polynomial.coeff_map]
    change _ = ‖(p.coeff i : ℂ)‖
    rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  have hi : ((p.coeff i).natAbs : ℝ) ≤ 2 ^ (d + h) := calc
    _ = ‖q.coeff i‖ := hn
    _ ≤ (q.natDegree.choose i : ℝ) * q.mahlerMeasure := q.norm_coeff_le_choose_mul_mahlerMeasure i
    _ ≤ (d.choose i : ℝ) * q.mahlerMeasure :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose i hq) q.mahlerMeasure_nonneg
    _ ≤ (2 : ℝ) ^ d * 2 ^ h :=
      mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow d i) hm q.mahlerMeasure_nonneg (by positivity)
    _ = 2 ^ (d + h) := (pow_add _ _ _).symm
  exact_mod_cast hi

/-- Every complex root of the defining integer equation has the
same size bound for membership in the finite coefficient set. -/
theorem mem_scalars_of_mahlerMeasure (hp : p ≠ 0) (hd : p.natDegree ≤ d)
    (hm : (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ h)
    (hx : Polynomial.aeval x p = 0) : x ∈ scalars (d + h) :=
  ⟨p, mem_equations_of_mahlerMeasure hp hd hm, hx⟩

theorem mem_forms_of_mahlerMeasure (hD : f.totalDegree ≤ D)
    (hc : ∀ e, ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ d ∧
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ h ∧ Polynomial.aeval (f.coeff e) p = 0) :
    f ∈ forms I (max D (d + h)) := by
  refine ⟨hD.trans (le_max_left _ _), fun e => ?_⟩
  obtain ⟨p, hp, hd, hm, he⟩ := hc e
  exact scalars_mono (le_max_right _ _) (mem_scalars_of_mahlerMeasure hp hd hm he)

/-- If only the support is recorded, the equation `X = 0` accounts
for every coefficient outside it. -/
theorem mem_forms_of_support_mahlerMeasure (hD : f.totalDegree ≤ D)
    (hc : ∀ e ∈ f.support, ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ d ∧
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ h ∧ Polynomial.aeval (f.coeff e) p = 0) :
    f ∈ forms I (max 1 (max D (d + h))) := by
  refine ⟨by omega, fun e => ?_⟩
  by_cases he : e ∈ f.support
  · obtain ⟨p, hp, hd, hm, hx⟩ := hc e he
    exact scalars_mono (by omega : d + h ≤ max 1 (max D (d + h)))
      (mem_scalars_of_mahlerMeasure hp hd hm hx)
  · rw [MvPolynomial.notMem_support_iff.mp he]
    apply scalars_mono (le_max_left 1 _)
    refine ⟨Polynomial.X, ⟨Polynomial.X_ne_zero, by simp, ?_⟩, by simp⟩
    intro i
    rw [Polynomial.coeff_X]
    split <;> norm_num

/-- Bounds for the leading coefficient and all complex roots
give a bound for the measure with an explicit exponent. -/
theorem mahlerMeasure_le_of_norm_roots {q : Polynomial ℂ} {b : ℕ} (hd : q.natDegree ≤ d)
    (hl : ‖q.leadingCoeff‖ ≤ 2 ^ b) (hr : ∀ x ∈ q.roots, ‖x‖ ≤ 2 ^ h) :
    q.mahlerMeasure ≤ 2 ^ (b + h * d) := by
  have h1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  let g := fun x : ℂ => max 1 ‖x‖
  have hg : ∀ x ∈ q.roots, 0 ≤ g x := fun _ _ => zero_le_one.trans (le_max_left _ _)
  have hb : (q.roots.map g).prod ≤ ((2 : ℝ) ^ h) ^ q.roots.card := by
    simpa only [Multiset.map_const', Multiset.prod_replicate] using
      Multiset.prod_map_le_prod_map₀ g (fun _ => (2 : ℝ) ^ h) hg (fun x hx => max_le h1 (hr x hx))
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, pow_add, pow_mul]
  exact mul_le_mul hl (hb.trans (pow_le_pow_right₀ h1 (q.card_roots'.trans hd)))
    (Multiset.prod_map_nonneg hg) (by positivity)

theorem mem_forms_of_norm_roots {b : ℕ} (hD : f.totalDegree ≤ D)
    (hc : ∀ e ∈ f.support, ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ d ∧
      ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ ≤ 2 ^ b ∧
      (∀ x ∈ (p.map (Int.castRingHom ℂ)).roots, ‖x‖ ≤ 2 ^ h) ∧
      Polynomial.aeval (f.coeff e) p = 0) :
    f ∈ forms I (max 1 (max D (d + (b + h * d)))) := by
  apply mem_forms_of_support_mahlerMeasure hD
  intro e he
  obtain ⟨p, hp, hd, hl, hr, hx⟩ := hc e he
  exact ⟨p, hp, hd, mahlerMeasure_le_of_norm_roots (Polynomial.natDegree_map_le.trans hd) hl hr, hx⟩

end ZilberPink.HeightBox
