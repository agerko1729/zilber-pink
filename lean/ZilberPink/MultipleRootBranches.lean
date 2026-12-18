import Mathlib.Algebra.Polynomial.OfFn
import ZilberPink.ImplicitRoot

/-!
# Implicit branches through multiple roots

Some iterated derivative has a simple zero at each root of
a nonzero polynomial. Its analytic branch is a candidate for
the original root, provided the corresponding vanishing
condition persists.
-/

namespace ZilberPink.RootElimination

open Filter Coordinates
open scoped Topology

variable {d m : ℕ} {p : Vec d → Polynomial ℂ} {x : Vec d} {z : ℂ}

private theorem simple_branch (hd : ∀ᶠ y in 𝓝 x, (p y).natDegree ≤ m)
    (ha : ∀ k, AnalyticAt ℂ (fun y => (p y).coeff k) x)
    (hz : (p x).eval z = 0) (he : (p x).derivative.eval z ≠ 0) :
    ∃ g : Vec d → ℂ, AnalyticAt ℂ g x ∧ g x = z ∧
      ∀ᶠ t in 𝓝 (x, z), (p t.1).eval t.2 = 0 ↔ t.2 = g t.1 := by
  classical
  let P : Polynomial (Vec d → ℂ) := Polynomial.ofFn (m + 1) fun k y => (p y).coeff k.val
  let v := Pi.evalRingHom (fun _ : Vec d => ℂ)
  have hm : ∀ᶠ y in 𝓝 x, P.map (v y) = p y := by
    filter_upwards [hd] with y hy
    ext k
    rw [Polynomial.coeff_map]
    by_cases h : k < m + 1
    · simp [P, h, v]
    · unfold P
      rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h), map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have ha' (j) : AnalyticAt ℂ (fun y => v y (P.coeff j)) x := by
    refine (ha j).congr ?_
    filter_upwards [hm] with y hy
    rw [← hy, Polynomial.coeff_map]
  have h₀ := hm.self_of_nhds
  obtain ⟨g, hg, hg₀, h⟩ := exists_analytic_root_of_coefficients v P (z := z) ha'
    (by rwa [Polynomial.eval₂_eq_eval_map, h₀])
    (by rwa [Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map, h₀])
  refine ⟨g, hg, hg₀, ?_⟩
  have ht : Tendsto Prod.swap (𝓝 (x, z)) (𝓝 (z, x)) := continuous_swap.tendsto _
  filter_upwards [ht.eventually h, continuous_fst.continuousAt.eventually hm] with t h' h''
  change P.eval₂ (v t.1) t.2 = 0 ↔ t.2 = g t.1 at h'
  rwa [Polynomial.eval₂_eq_eval_map, h''] at h'

theorem exists_simple_derivative {p : Polynomial ℂ} (hp : p.Monic) (hm : p.natDegree = m)
    (hz : p.eval z = 0) :
    ∃ k : Fin m, (Polynomial.derivative^[k.val] p).eval z = 0 ∧
      (Polynomial.derivative^[k.val] p).derivative.eval z ≠ 0 := by
  by_contra! hn
  have h (k : ℕ) (hk : k ≤ m) : (Polynomial.derivative^[k] p).eval z = 0 := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hn ⟨k, Nat.lt_of_succ_le hk⟩ (ih (Nat.le_of_succ_le hk))
  have he := h m le_rfl
  have hd : (Polynomial.derivative^[m] p).natDegree = 0 := by
    have h' := Polynomial.natDegree_iterate_derivative p m
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← hm, Polynomial.coeff_natDegree, hp.leadingCoeff] at he
  simp [Nat.factorial_ne_zero] at he

theorem analytic_derivative_coeff (ha : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x) (k j : ℕ) :
    AnalyticAt ℂ (fun y => (Polynomial.derivative^[k] (p y)).coeff j) x := by
  simp_rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  exact analyticAt_const.fun_mul (ha _)

theorem derivative_bound (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, (Polynomial.derivative^[k] (p y)).natDegree ≤ m :=
  hp.mono fun y hy => ((Polynomial.natDegree_iterate_derivative (p y) k).trans
    (Nat.sub_le _ _)).trans_eq hy.2

theorem multiple_branch (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (ha : ∀ k, AnalyticAt ℂ (fun y => (p y).coeff k) x) (hz : (p x).eval z = 0) :
    ∃ (g : Vec d → ℂ) (k : Fin m), AnalyticAt ℂ g x ∧ g x = z ∧
      (Polynomial.derivative^[k.val] (p x)).eval z = 0 ∧
      ∀ᶠ t in 𝓝 (x, z), (Polynomial.derivative^[k.val] (p t.1)).eval t.2 = 0 → t.2 = g t.1 := by
  obtain ⟨k, h, h'⟩ := exists_simple_derivative hp.self_of_nhds.1 hp.self_of_nhds.2 hz
  obtain ⟨g, hg, hg₀, he⟩ := simple_branch (derivative_bound hp k.val)
    (analytic_derivative_coeff ha k.val) h h'
  exact ⟨g, k, hg, hg₀, h, he.mono fun _ hh => hh.mp⟩

end ZilberPink.RootElimination
