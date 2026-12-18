import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Ideal.Maps

/-!
# Specialization of one polynomial variable

Over a domain, a specialization of the coefficients that preserves
their relations extends freely in one variable or is controlled by
one equation away from the zero locus of its leading coefficient.
Pseudo-division keeps all auxiliary coefficients in the original ring.
-/

namespace ZilberPink.Specialization

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem zero_of_map_zero {g h : R →+* S} (hk : RingHom.ker g ≤ RingHom.ker h)
    {q : R[X]} (hq : q.map g = 0) (w : S) : q.eval₂ h w = 0 := by
  have hm : q.map h = 0 := by
    ext i
    rw [coeff_map, coeff_zero]
    apply RingHom.mem_ker.mp
    apply hk
    rw [RingHom.mem_ker, ← coeff_map, hq, coeff_zero]
  rw [eval₂_eq_eval_map, hm, eval_zero]

variable [IsDomain R] [IsDomain S]

private theorem step_degree {q f : R[X]} (hq : q ≠ 0) (hf : f ≠ 0)
    (hd : f.natDegree ≤ q.natDegree) :
    (C f.leadingCoeff * q - C q.leadingCoeff * X ^ (q.natDegree - f.natDegree) * f).degree
      < q.degree := by
  have hfl := leadingCoeff_ne_zero.mpr hf
  have hql := leadingCoeff_ne_zero.mpr hq
  have ha : (C f.leadingCoeff * q).degree = q.degree := degree_C_mul hfl
  refine lt_of_lt_of_eq (degree_sub_lt ?_ (mul_ne_zero (C_ne_zero.mpr hfl) hq) ?_) ha
  · rw [ha, degree_mul, degree_C_mul_X_pow _ hql, degree_eq_natDegree hq,
      degree_eq_natDegree hf, ← Nat.cast_add, Nat.sub_add_cancel hd]
  · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul_X_pow, leadingCoeff_C,
      leadingCoeff_C, mul_comm]

private theorem transfer {g h : R →+* S} (hk : RingHom.ker g ≤ RingHom.ker h)
    {z w : S} {f : R[X]} (hf : f.eval₂ g z = 0) (hl : h f.leadingCoeff ≠ 0)
    (hw : f.eval₂ h w = 0)
    (hm : ∀ q : R[X], q.eval₂ g z = 0 → q.map g ≠ 0 → f.natDegree ≤ q.natDegree)
    (q : R[X]) (hq : q.eval₂ g z = 0) : q.eval₂ h w = 0 := by
  by_cases hqg : q.map g = 0
  · exact zero_of_map_zero hk hqg w
  have hq' : q ≠ 0 := by rintro rfl; simp at hqg
  have hf' : f ≠ 0 := by rintro rfl; simp at hl
  let b := C q.leadingCoeff * X ^ (q.natDegree - f.natDegree)
  let t := C f.leadingCoeff * q - b * f
  have ht : t.eval₂ g z = 0 := by simp only [t, eval₂_sub, eval₂_mul, hq, hf, mul_zero, sub_self]
  have hlt : t.degree < q.degree := step_degree hq' hf' (hm q hq hqg)
  have he := transfer hk hf hl hw hm t ht
  simp only [t, eval₂_sub, eval₂_mul, eval₂_C, hw, mul_zero, sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hl
termination_by q

omit [IsDomain R] [IsDomain S] in
private theorem least_relation (g : R →+* S) (z : S) :
    (∀ (h : R →+* S), RingHom.ker g ≤ RingHom.ker h → ∀ (w : S) (q : R[X]),
      q.eval₂ g z = 0 → q.eval₂ h w = 0) ∨
    ∃ f : R[X], f.eval₂ g z = 0 ∧ g f.leadingCoeff ≠ 0 ∧ f.map g ≠ 0 ∧
      ∀ q : R[X], q.eval₂ g z = 0 → q.map g ≠ 0 → f.natDegree ≤ q.natDegree := by
  classical
  by_cases he : ∃ d : ℕ, ∃ f : R[X], f.natDegree = d ∧ f.eval₂ g z = 0 ∧ f.map g ≠ 0
  · right
    obtain ⟨f, hd, hf, hfg⟩ := Nat.find_spec he
    have hm (q : R[X]) (hq : q.eval₂ g z = 0) (hng : q.map g ≠ 0) :
        f.natDegree ≤ q.natDegree := by
      rw [hd]
      exact Nat.find_min' he ⟨q, rfl, hq, hng⟩
    have hl : g f.leadingCoeff ≠ 0 := by
      intro h
      have hmap : f.eraseLead.map g = f.map g := by
        have hh := congrArg (Polynomial.map g) f.eraseLead_add_monomial_natDegree_leadingCoeff
        simpa only [Polynomial.map_add, map_monomial, h, monomial_zero_right, add_zero] using hh
      have hv : f.eraseLead.eval₂ g z = 0 := by rw [eval₂_eq_eval_map, hmap, ← eval₂_eq_eval_map, hf]
      have hn : f.eraseLead.map g ≠ 0 := by rwa [hmap]
      rcases f.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hd' | hd'
      · exact (hm _ hv hn).not_gt hd'
      · simp [hd'] at hn
    exact ⟨f, hf, hl, hfg, hm⟩
  · left
    intro h hk w q hq
    apply zero_of_map_zero hk _ w
    by_contra hn
    exact he ⟨q.natDegree, q, rfl, hq, hn⟩

/-- To preserve every polynomial relation at the new variable it suffices
to preserve the coefficient relations and, in the algebraic case, one
equation with a nonvanishing leading coefficient. -/
theorem one_step (g : R →+* S) (z : S) :
    (∀ (h : R →+* S), RingHom.ker g ≤ RingHom.ker h → ∀ (w : S) (q : R[X]),
      q.eval₂ g z = 0 → q.eval₂ h w = 0) ∨
    ∃ f : R[X], f.eval₂ g z = 0 ∧ g f.leadingCoeff ≠ 0 ∧
      ∀ (h : R →+* S), RingHom.ker g ≤ RingHom.ker h → ∀ w : S,
        h f.leadingCoeff ≠ 0 → f.eval₂ h w = 0 → ∀ q : R[X], q.eval₂ g z = 0 → q.eval₂ h w = 0 := by
  rcases least_relation g z with h | ⟨f, hf, hl, _, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨f, hf, hl, fun h hk w hl' hw => transfer hk hf hl' hw hm⟩

/-- In characteristic zero, the controlling equation has a simple root.
A multiple root would give a nontrivial relation of lower degree by
formal differentiation. -/
theorem one_step_unramified [CharZero S] (g : R →+* S) (z : S) :
    (∀ (h : R →+* S), RingHom.ker g ≤ RingHom.ker h → ∀ (w : S) (q : R[X]),
      q.eval₂ g z = 0 → q.eval₂ h w = 0) ∨
    ∃ f : R[X], f.eval₂ g z = 0 ∧ g f.leadingCoeff ≠ 0 ∧ f.derivative.eval₂ g z ≠ 0 ∧
      ∀ (h : R →+* S), RingHom.ker g ≤ RingHom.ker h → ∀ w : S,
        h f.leadingCoeff ≠ 0 → f.eval₂ h w = 0 → ∀ q : R[X], q.eval₂ g z = 0 → q.eval₂ h w = 0 := by
  rcases least_relation g z with h | ⟨f, hf, hl, hfg, hm⟩
  · exact Or.inl h
  right
  have hd : (f.map g).natDegree ≠ 0 := by
    intro h
    have he := eq_C_of_natDegree_eq_zero h
    rw [eval₂_eq_eval_map, he, eval_C] at hf
    exact hfg (by rw [he, hf, C_0])
  have hD : f.derivative.map g ≠ 0 := by
    rw [← derivative_map]
    exact fun h => hd (natDegree_eq_zero_of_derivative_eq_zero h)
  have hf' : f.natDegree ≠ 0 := ne_of_gt ((Nat.pos_of_ne_zero hd).trans_le natDegree_map_le)
  have hv : f.derivative.eval₂ g z ≠ 0 := fun h =>
    (hm _ h hD).not_gt (natDegree_derivative_lt hf')
  exact ⟨f, hf, hl, hv, fun h hk w hl' hw => transfer hk hf hl' hw hm⟩

end ZilberPink.Specialization
