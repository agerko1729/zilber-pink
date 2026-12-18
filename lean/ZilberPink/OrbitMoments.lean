import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import ZilberPink.VerticalPolynomial

/-!
# Finite moments of a family of points

Newton identities give an analytic characteristic polynomial
for each coordinate. Its recurrence extends the bounded mixed
moments to arbitrary exponents.
-/

namespace ZilberPink.ComplexGerms.OrbitSymmetric

open Coordinates Filter
open scoped Topology

variable {I : Type} [Fintype I] {k d : ℕ} {x : Vec k}

private noncomputable def sym (v : I → ℂ) (n : ℕ) : ℂ :=
  MvPolynomial.eval v (MvPolynomial.esymm I ℂ n)

private theorem analytic_sym {v : I → Vec k → ℂ}
    (h : ∀ n ≤ Fintype.card I, AnalyticAt ℂ (fun t => ∑ i, v i t ^ n) x)
    (n : ℕ) (hn : n ≤ Fintype.card I) :
    AnalyticAt ℂ (fun t => sym (fun i => v i t) n) x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simpa [sym] using (analyticAt_const : AnalyticAt ℂ (fun _ : Vec k => (1 : ℂ)) x)
    let s := (Finset.antidiagonal n).filter fun a : ℕ × ℕ => a.1 < n
    have he (t : Vec k) : sym (fun i => v i t) n =
        ((-1 : ℂ) ^ (n + 1) * ∑ a ∈ s, (-1 : ℂ) ^ a.1 * sym (fun i => v i t) a.1 *
          ∑ i, v i t ^ a.2) / n := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hz), mul_comm]
      have hh := congrArg (MvPolynomial.eval (fun i => v i t)) (MvPolynomial.mul_esymm_eq_sum I ℂ n)
      simpa only [map_mul, map_pow, map_natCast, map_neg, map_one, map_sum, MvPolynomial.psum,
        MvPolynomial.eval_X, sym, s] using hh
    simp_rw [he]
    refine (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun a ha => ?_)).div
      analyticAt_const (Nat.cast_ne_zero.mpr hz)
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp ha
    have hl := Finset.mem_antidiagonal.mp ha
    exact (analyticAt_const.fun_mul (ih _ hb (hb.le.trans hn))).fun_mul (h _ (by omega))

private theorem characteristic (v : I → ℂ) (z : ℂ) :
    (∏ i, (z - v i)) = z ^ Fintype.card I +
      ∑ j ∈ Finset.range (Fintype.card I), sym (fun i => -v i) (j + 1) * z ^ (Fintype.card I - (j + 1)) := by
  let e := Polynomial.eval₂RingHom (MvPolynomial.eval (fun i => -v i)) z
  have he := congrArg e (MvPolynomial.prod_C_add_X_eq_sum_esymm ℂ I)
  simp only [map_prod, map_sum, map_add, map_pow, map_mul, e, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, Polynomial.eval₂_C, MvPolynomial.eval_X, ← sub_eq_add_neg] at he
  rw [Finset.sum_range_succ'] at he
  simpa only [sym, MvPolynomial.esymm_zero, map_one, one_mul, Nat.sub_zero, add_comm] using he

variable {X : I → Vec k → Vec d}

def BoundedMoments (X : I → Vec k → Vec d) (x : Vec k) : Prop :=
  ∀ b : Fin d → Fin (Fintype.card I + 1), AnalyticAt ℂ (fun t => ∑ i, ∏ j, X i t j ^ (b j).val) x

noncomputable def monomial (b : Fin d → ℕ) (v : Vec d) : ℂ := ∏ j, v j ^ b j

theorem monomial_update (b : Fin d → ℕ) (v : Vec d) (j : Fin d) (n : ℕ) :
    monomial (Function.update b j n) v = v j ^ n * ∏ l ∈ Finset.univ.erase j, v l ^ b l := by
  unfold monomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

theorem monomial_eq (b : Fin d → ℕ) (v : Vec d) (j : Fin d) :
    monomial b v = v j ^ b j * ∏ l ∈ Finset.univ.erase j, v l ^ b l :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

namespace BoundedMoments

variable (hm : BoundedMoments X x)
include hm

private theorem small_moment (b : Fin d → ℕ) (hb : ∀ j, b j ≤ Fintype.card I) :
    AnalyticAt ℂ (fun t => ∑ i, monomial b (X i t)) x :=
  hm fun j => ⟨b j, Nat.lt_succ_of_le (hb j)⟩

private theorem analytic_coeff (j : Fin d) (n : ℕ) (hn : n ≤ Fintype.card I) :
    AnalyticAt ℂ (fun t => sym (fun i => -X i t j) n) x := by
  refine analytic_sym (v := fun i t => -X i t j) ?_ n hn
  intro l hl
  have hb (q : Fin d) : Function.update (0 : Fin d → ℕ) j l q ≤ Fintype.card I := by
    by_cases h : q = j
    · rwa [h, Function.update_self]
    · rw [Function.update_of_ne h]
      exact Nat.zero_le _
  have ha := hm.small_moment (Function.update 0 j l) hb
  simp only [monomial_update, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at ha
  have he (t : Vec k) : (∑ i, (-X i t j) ^ l) = (-1 : ℂ) ^ l * ∑ i, X i t j ^ l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => neg_pow _ _
  simp_rw [he]
  exact analyticAt_const.fun_mul ha

theorem analytic_characteristic (j : Fin d) (z : ℂ) :
    AnalyticAt ℂ (fun p : Vec k × ℂ => ∏ i, (p.2 - X i p.1 j)) (x, z) := by
  simp_rw [characteristic]
  refine (analyticAt_snd.pow _).add (Finset.analyticAt_fun_sum _ fun l hl => ?_)
  have hf : AnalyticAt ℂ (fun p : Vec k × ℂ => sym (fun i => -X i p.1 j) (l + 1)) (x, z) :=
    (hm.analytic_coeff j (l + 1) (Finset.mem_range.mp hl)).comp_of_eq analyticAt_fst rfl
  exact hf.fun_mul (analyticAt_snd.pow _)

theorem analytic_moment (b : Fin d → ℕ) :
    AnalyticAt ℂ (fun t => ∑ i, monomial b (X i t)) x := by
  classical
  let N := Fintype.card I
  suffices ∀ (s : ℕ) (b : Fin d → ℕ), (∑ j, b j) = s →
      AnalyticAt ℂ (fun t => ∑ i, monomial b (X i t)) x from this _ b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro b hs
    by_cases h : ∀ j, b j ≤ N
    · exact hm.small_moment b h
    push Not at h
    obtain ⟨j, hj⟩ := h
    let b' := fun l => Function.update b j (N - (l + 1) + (b j - N))
    let c := fun l t => sym (fun i => -X i t j) (l + 1)
    have he (t : Vec k) (i : I) : monomial b (X i t) =
        -(∑ l ∈ Finset.range N, c l t * monomial (b' l) (X i t)) := by
      have hp := characteristic (fun u => X u t j) (X i t j)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at hp
      have hq : X i t j ^ N = -(∑ l ∈ Finset.range N, c l t * X i t j ^ (N - (l + 1))) :=
        eq_neg_of_add_eq_zero_left hp.symm
      rw [monomial_eq _ _ j, show X i t j ^ b j = X i t j ^ N * X i t j ^ (b j - N) by
        rw [← pow_add, Nat.add_sub_of_le hj.le], hq, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by simp only [b', monomial_update, pow_add, mul_assoc]
    have hsum (t : Vec k) : (∑ i, monomial b (X i t)) =
        -(∑ l ∈ Finset.range N, c l t * ∑ i, monomial (b' l) (X i t)) := by
      simp_rw [he, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hsum]
    refine (Finset.analyticAt_fun_sum _ fun l hl => ?_).neg
    have hl' := Finset.mem_range.mp hl
    have hlt : (∑ u, b' l u) < s := by
      rw [← hs, ← Finset.add_sum_erase _ b (Finset.mem_univ j)]
      unfold b'
      rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      omega
    exact (hm.analytic_coeff j (l + 1) hl').fun_mul (ih _ hlt _ rfl)

theorem exists_axis (hX : ∀ i, ContinuousAt (X i) x) (j : Fin d) (z : ℂ) :
    ∃ (m : ℕ) (c : Vec k → Vec m), AnalyticAt ℂ c x ∧ c x = 0 ∧
      ∀ i, X i x j = z → ∀ᶠ t in 𝓝 x, Weierstrass.monic (c t) (X i t j - z) = 0 := by
  let f := fun p : Vec k × ℂ => ∏ i, (p.2 - X i p.1 j)
  have hn : analyticOrderAt (fun w : ℂ => f (x, z + w)) 0 ≠ ⊤ := by
    intro hh
    have ha : AnalyticOnNhd ℂ (fun w : ℂ => f (x, z + w)) Set.univ := by
      intro w _
      change AnalyticAt ℂ (fun u : ℂ => ∏ i, (z + u - X i x j)) w
      exact Finset.analyticAt_fun_prod _ fun _ _ => (analyticAt_const.add analyticAt_id).sub analyticAt_const
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (fun w => ha w (Set.mem_univ _))).mp hh
    obtain ⟨u, hu⟩ := (Set.finite_range (fun i => X i x j)).exists_notMem
    have he := congrFun hz (u - z)
    simp only [f, add_sub_cancel, Pi.zero_apply] at he
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp he
    exact hu ⟨i, (sub_eq_zero.mp hi).symm⟩
  obtain ⟨m, c, hc, h₀, he⟩ := Weierstrass.prepare_at (hm.analytic_characteristic j z) hn
  refine ⟨m, c, hc, h₀, fun i hi => ?_⟩
  have ht : Tendsto (fun t => (t, X i t j)) (𝓝 x) (𝓝 (x, z)) := by
    rw [← hi]
    exact (continuousAt_id.prodMk ((continuous_apply j).continuousAt.comp (hX i))).tendsto
  exact (ht.eventually he).mono fun t h => h.mp (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))

end BoundedMoments
end ZilberPink.ComplexGerms.OrbitSymmetric
