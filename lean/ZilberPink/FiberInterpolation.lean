import Mathlib.LinearAlgebra.Lagrange
import ZilberPink.GenericPolynomial

/-!
# Interpolating a polynomial from generic finite fibers

The nodal polynomial of a finite fiber has degree equal to
its cardinality. At finitely many fixed evaluation nodes,
generic holomorphy and polynomial growth give polynomials
in the base coordinates. Interpolation assembles these
values simultaneously outside exceptional germs.
-/

namespace ZilberPink.ComplexGerms

open Filter Coordinates
open scoped Topology

variable {d : ℕ} (L : Vec d → Finset ℂ)
    (ha : ∀ x ≠ 0, ∀ᶠ y in generic x, ∀ w : ℂ, AnalyticAt ℂ
      (fun v : Vec d × ℂ => ∏ z ∈ L v.1, (v.2 - z)) (y, w))
    {N : ℕ} (hn : ∀ x ≠ 0, (L x).card ≤ N)
    {C : ℝ} (hc : ∀ x ≠ 0, ∀ z ∈ L x, ‖z‖ ≤ C * ‖x‖)

include ha hn hc

private theorem polynomial_at_node (w : ℂ) :
    ∃ p : MvPolynomial (Fin d) ℂ, ∀ x ≠ 0, ∀ᶠ y in generic x,
      (∏ z ∈ L y, (w - z)) = MvPolynomial.eval y p := by
  let B := max 1 (max ‖w‖ C)
  refine exists_polynomial_of_growth (C := B ^ N) (N := N) ?_ ?_
  · intro x hx
    filter_upwards [ha x hx] with y hy
    have ht : AnalyticAt ℂ (fun v : Vec d => (v, w)) y := analyticAt_id.prod analyticAt_const
    exact (hy w).comp_of_eq ht rfl
  · intro x hx
    let D := B * (1 + ‖x‖)
    have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (le_add_of_nonneg_right (norm_nonneg _))
    have hfac (z : ℂ) (hz : z ∈ L x) : ‖w - z‖ ≤ D := by
      unfold D
      rw [mul_add, mul_one]
      apply (norm_sub_le _ _).trans
      refine add_le_add ((le_max_left _ _).trans (le_max_right _ _)) ((hc x hx z hz).trans ?_)
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)
    calc
      _ ≤ ∏ z ∈ L x, ‖w - z‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _z ∈ L x, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
      _ = D ^ (L x).card := Finset.prod_const _
      _ ≤ D ^ N := pow_le_pow_right₀ hD (hn x hx)
      _ = _ := mul_pow _ _ _

/-- The specialized polynomial is generically the entire
nodal polynomial, including when the fiber is empty. -/
theorem interpolate_fibers :
    ∃ q : Polynomial (MvPolynomial (Fin d) ℂ), ∀ x ≠ 0, ∀ᶠ y in generic x,
      q.map (MvPolynomial.eval y) = Lagrange.nodal (L y) id := by
  classical
  let v := fun i : Fin (N + 1) => (i.val : ℂ)
  have hv : Function.Injective v := fun _ _ h => Fin.ext (Nat.cast_injective h)
  choose r hr using fun i => polynomial_at_node L ha hn hc (v i)
  let s : Finset (Fin (N + 1)) := Finset.univ
  let q := ∑ i ∈ s, Polynomial.C (r i) * (Lagrange.basis s v i).map MvPolynomial.C
  refine ⟨q, fun x hx => ?_⟩
  filter_upwards [eventually_all.mpr (fun i => hr i x hx),
    (eventually_ne_nhds hx).filter_mono generic_le_nhds] with y hy hy₀
  have hmap : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id ℂ :=
    RingHom.ext fun _ => MvPolynomial.eval_C _
  have hq : q.map (MvPolynomial.eval y) =
      Lagrange.interpolate s v (fun i => MvPolynomial.eval y (r i)) := by
    unfold q
    rw [Polynomial.map_sum, Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hmap, Polynomial.map_id]
  rw [hq]
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ hv.injOn
  · rw [Lagrange.degree_nodal, show s.card = N + 1 by simp [s]]
    exact_mod_cast Nat.lt_succ_of_le (hn y hy₀)
  · intro i _
    rw [Lagrange.eval_nodal]
    exact hy i

end ZilberPink.ComplexGerms
