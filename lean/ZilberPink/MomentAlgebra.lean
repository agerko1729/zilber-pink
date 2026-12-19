import ZilberPink.OrbitMoments

/-!
# Algebras containing the moments of a finite family

If a complex algebra of functions contains the bounded mixed
moments, it contains the characteristic coefficients of every
coordinate and the moments in all degrees.
-/

namespace ZilberPink.ComplexGerms.MomentAlgebra

open Coordinates Filter OrbitSymmetric
open scoped Topology

variable {I Y : Type} [Fintype I] {d : ℕ} {R : Subalgebra ℂ (Y → ℂ)}

theorem constant_mem (R : Subalgebra ℂ (Y → ℂ)) (z : ℂ) : (fun _ => z) ∈ R :=
  R.algebraMap_mem z

private theorem sum_mem {J : Type} {v : J → Y → ℂ} (s : Finset J) (h : ∀ j ∈ s, v j ∈ R) :
    (fun t => ∑ j ∈ s, v j t) ∈ R := by
  simp_rw [← Finset.sum_apply]
  exact R.sum_mem h

noncomputable def sym (v : I → ℂ) (n : ℕ) : ℂ :=
  MvPolynomial.eval v (MvPolynomial.esymm I ℂ n)

private theorem sym_mem {v : I → Y → ℂ}
    (h : ∀ n ≤ Fintype.card I, (fun t => ∑ i, v i t ^ n) ∈ R)
    (n : ℕ) (hn : n ≤ Fintype.card I) :
    (fun t => sym (fun i => v i t) n) ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simpa [sym] using constant_mem R 1
    let s := (Finset.antidiagonal n).filter fun a : ℕ × ℕ => a.1 < n
    have he (t : Y) : sym (fun i => v i t) n =
        ((-1 : ℂ) ^ (n + 1) * ∑ a ∈ s, (-1 : ℂ) ^ a.1 * sym (fun i => v i t) a.1 *
          ∑ i, v i t ^ a.2) / n := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hz), mul_comm]
      have hh := congrArg (MvPolynomial.eval (fun i => v i t)) (MvPolynomial.mul_esymm_eq_sum I ℂ n)
      simpa only [map_mul, map_pow, map_natCast, map_neg, map_one, map_sum, MvPolynomial.psum,
        MvPolynomial.eval_X, sym, s] using hh
    simp_rw [he, div_eq_mul_inv]
    refine R.mul_mem (R.mul_mem (constant_mem R _) (sum_mem s fun a ha => ?_)) (constant_mem R _)
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp ha
    have hl := Finset.mem_antidiagonal.mp ha
    exact R.mul_mem (R.mul_mem (constant_mem R _) (ih _ hb (hb.le.trans hn))) (h _ (by omega))

theorem characteristic (v : I → ℂ) (z : ℂ) :
    (∏ i, (z - v i)) = z ^ Fintype.card I +
      ∑ j ∈ Finset.range (Fintype.card I), sym (fun i => -v i) (j + 1) * z ^ (Fintype.card I - (j + 1)) := by
  let e := Polynomial.eval₂RingHom (MvPolynomial.eval (fun i => -v i)) z
  have he := congrArg e (MvPolynomial.prod_C_add_X_eq_sum_esymm ℂ I)
  simp only [map_prod, map_sum, map_add, map_pow, map_mul, e, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, Polynomial.eval₂_C, MvPolynomial.eval_X, ← sub_eq_add_neg] at he
  rw [Finset.sum_range_succ'] at he
  simpa only [sym, MvPolynomial.esymm_zero, map_one, one_mul, Nat.sub_zero, add_comm] using he

variable {X : I → Y → Vec d}

def Moments (X : I → Y → Vec d) (R : Subalgebra ℂ (Y → ℂ)) : Prop :=
  ∀ b : Fin d → Fin (Fintype.card I + 1), (fun t => ∑ i, ∏ j, X i t j ^ (b j).val) ∈ R

namespace Moments

variable (hm : Moments X R)
include hm

private theorem small_moment (b : Fin d → ℕ) (hb : ∀ j, b j ≤ Fintype.card I) :
    (fun t => ∑ i, monomial b (X i t)) ∈ R :=
  hm fun j => ⟨b j, Nat.lt_succ_of_le (hb j)⟩

theorem coeff_mem (j : Fin d) (n : ℕ) (hn : n ≤ Fintype.card I) :
    (fun t => sym (fun i => -X i t j) n) ∈ R := by
  refine sym_mem (v := fun i t => -X i t j) ?_ n hn
  intro l hl
  have hb (q : Fin d) : Function.update (0 : Fin d → ℕ) j l q ≤ Fintype.card I := by
    by_cases h : q = j
    · rwa [h, Function.update_self]
    · rw [Function.update_of_ne h]
      exact Nat.zero_le _
  have ha := hm.small_moment (Function.update 0 j l) hb
  simp only [monomial_update, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at ha
  have he (t : Y) : (∑ i, (-X i t j) ^ l) = (-1 : ℂ) ^ l * ∑ i, X i t j ^ l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => neg_pow _ _
  simp_rw [he]
  exact R.mul_mem (constant_mem R _) ha

theorem moment_mem (b : Fin d → ℕ) :
    (fun t => ∑ i, monomial b (X i t)) ∈ R := by
  classical
  let N := Fintype.card I
  suffices ∀ (s : ℕ) (b : Fin d → ℕ), (∑ j, b j) = s →
      (fun t => ∑ i, monomial b (X i t)) ∈ R from this _ b rfl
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
    have he (t : Y) (i : I) : monomial b (X i t) =
        -(∑ l ∈ Finset.range N, c l t * monomial (b' l) (X i t)) := by
      have hp := characteristic (fun u => X u t j) (X i t j)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at hp
      have hq : X i t j ^ N = -(∑ l ∈ Finset.range N, c l t * X i t j ^ (N - (l + 1))) :=
        eq_neg_of_add_eq_zero_left hp.symm
      rw [monomial_eq _ _ j, show X i t j ^ b j = X i t j ^ N * X i t j ^ (b j - N) by
        rw [← pow_add, Nat.add_sub_of_le hj.le], hq, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by simp only [b', monomial_update, pow_add, mul_assoc]
    have hsum (t : Y) : (∑ i, monomial b (X i t)) =
        -(∑ l ∈ Finset.range N, c l t * ∑ i, monomial (b' l) (X i t)) := by
      simp_rw [he, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hsum]
    refine R.neg_mem (sum_mem _ fun l hl => ?_)
    have hl' := Finset.mem_range.mp hl
    have hlt : (∑ u, b' l u) < s := by
      rw [← hs, ← Finset.add_sum_erase _ b (Finset.mem_univ j)]
      unfold b'
      rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      omega
    exact R.mul_mem (hm.coeff_mem j (l + 1) hl') (ih _ hlt _ rfl)

end Moments

open Weierstrass

private def Trace (X : I → Y → Vec d) (R : Subalgebra ℂ (Y → ℂ)) (u : I → Y → ℂ) : Prop :=
  ∀ b, (fun t => ∑ i, u i t * monomial b (X i t)) ∈ R

/-- Profiles preserving the membership of all mixed moments in the algebra. -/
def profiles (X : I → Y → Vec d) (R : Subalgebra ℂ (Y → ℂ)) : Subring (I → Y → ℂ) where
  carrier := {v | ∀ u, Trace X R u → Trace X R (v * u)}
  zero_mem' _ _ b := by simp only [zero_mul, Pi.zero_apply, Finset.sum_const_zero]; exact R.zero_mem
  one_mem' _ hu := by rwa [one_mul]
  mul_mem' hv hw u hu := by rw [mul_assoc]; exact hv _ (hw u hu)
  add_mem' hv hw u hu b := by
    rw [add_mul]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact R.add_mem (hv u hu b) (hw u hu b)
  neg_mem' hv u hu b := by
    rw [neg_mul]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    exact R.neg_mem (hv u hu b)

theorem scalar_mem {f : Y → ℂ} (hf : f ∈ R) : (fun _ : I => f) ∈ profiles X R := by
  intro u hu b
  simp only [Pi.mul_apply, mul_assoc, ← Finset.mul_sum]
  exact R.mul_mem hf (hu b)

theorem coordinate_mem (j : Fin d) : (fun i t => X i t j) ∈ profiles X R := by
  intro u hu b
  have he (i : I) (t : Y) : (X i t j * u i t) * monomial b (X i t) =
      u i t * monomial (Function.update b j (b j + 1)) (X i t) := by
    rw [monomial_update, monomial_eq b _ j, pow_succ']
    ring
  simp only [Pi.mul_apply, he]
  exact hu _

theorem Moments.sum_mem (hm : Moments X R) {u : I → Y → ℂ}
    (hu : u ∈ profiles X R) : (fun t => ∑ i, u i t) ∈ R := by
  have h₁ : Trace X R 1 := fun b => by simpa only [Pi.one_apply, one_mul] using hm.moment_mem b
  simpa only [mul_one, monomial, Pi.zero_apply, pow_zero, Finset.prod_const_one] using hu 1 h₁ 0

theorem lower_mem {m : ℕ} {c : Fin m → I → Y → ℂ} (hc : ∀ l, c l ∈ profiles X R)
    {v : I → Y → ℂ} (hv : v ∈ profiles X R) :
    (fun i t => lower (fun l => c l i t) (v i t)) ∈ profiles X R := by
  have he : (fun i t => lower (fun l => c l i t) (v i t)) = ∑ l : Fin m, c l * v ^ (l : ℕ) := by
    funext i t
    simp only [lower, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
  rw [he]
  exact (profiles X R).sum_mem fun l _ => (profiles X R).mul_mem (hc l) ((profiles X R).pow_mem hv _)

private def equalValues (u v : Y) : Subalgebra ℂ (Y → ℂ) where
  carrier := {f | f u = f v}
  algebraMap_mem' _ := rfl
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' h g := congrArg₂ (· + ·) h g
  mul_mem' h g := congrArg₂ (· * ·) h g

theorem exists_eq_of_moments {u v : Y}
    (h : ∀ b : Fin d → Fin (Fintype.card I + 1),
      (∑ i, ∏ j, X i u j ^ (b j).val) = ∑ i, ∏ j, X i v j ^ (b j).val) (i : I) :
    ∃ j, X j v = X i u := by
  classical
  by_contra! hn
  let R := equalValues u v
  have hm : Moments X R := h
  let s := (Finset.univ.image (fun j => X j u) ∪ Finset.univ.image (fun j => X j v)).erase (X i u)
  have he (y : s) : ∃ l, X i u l ≠ y.val l := by
    by_contra! he
    exact (Finset.mem_erase.mp y.property).1 (funext he).symm
  choose l hl using he
  let F := fun z : Vec d => ∏ y : s, (z (l y) - y.val (l y))
  have hF : (fun j t => F (X j t)) ∈ profiles X R := by
    have heq : (fun j t => F (X j t)) = ∏ y : s, fun j t => X j t (l y) - y.val (l y) := by
      funext j t
      simp only [F, Finset.prod_apply]
    rw [heq]
    exact (profiles X R).prod_mem fun y _ =>
      (profiles X R).sub_mem (coordinate_mem _) (scalar_mem (constant_mem R _))
  have hz (z) (h : z ∈ s) : F z = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨z, h⟩ : s)) (sub_self _)
  have hnon : F (X i u) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => sub_ne_zero.mpr (hl y)
  have hsum : (∑ j, F (X j u)) = ∑ j, F (X j v) := hm.sum_mem hF
  let J := Finset.univ.filter (fun j : I => X j u = X i u)
  have hj : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hc : (J.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hj⟩).ne'
  apply mul_ne_zero hc hnon
  calc
    (J.card : ℂ) * F (X i u) = ∑ j ∈ J, F (X i u) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ j, F (X j u) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hh
      · exact congrArg F hh.symm
      · exact (hz _ (Finset.mem_erase.mpr ⟨hh, Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_univ _, rfl⟩)⟩)).symm
    _ = ∑ j, F (X j v) := hsum
    _ = 0 := Finset.sum_eq_zero fun j _ => hz _ (Finset.mem_erase.mpr ⟨hn j, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩)

end ZilberPink.ComplexGerms.MomentAlgebra
