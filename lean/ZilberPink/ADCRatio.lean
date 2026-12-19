import ZilberPink.PolynomialSpecialization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
# Recovering a single-valued coordinate from equations

Pseudo-division reduces one coordinate to the roots of a
single polynomial. If those roots all have the same value,
Vieta's formula expresses that value in the coefficients.
-/

namespace ZilberPink.Specialization

variable {R S X : Type} [CommRing R] [CommRing S] [IsDomain S]

private theorem value_of_unique_root (q : Polynomial R) (h : R →+* ℂ) (z : ℂ)
    (hd : q.natDegree ≠ 0) (hl : h q.leadingCoeff ≠ 0)
    (hu : ∀ w : ℂ, q.eval₂ h w = 0 → w = z) :
    z = h (-q.nextCoeff) / h (q.natDegree * q.leadingCoeff) := by
  let p := q.map h
  have hp := IsAlgClosed.splits p
  have hD : p.natDegree = q.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero h hl
  have hc : p.leadingCoeff = h q.leadingCoeff := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero h hl
  have hn : p.nextCoeff = h q.nextCoeff := Polynomial.nextCoeff_map_of_leadingCoeff_ne_zero h hl
  have he : p.roots = Multiset.replicate q.natDegree z := by
    rw [← hD,hp.natDegree_eq_card_roots]
    refine Multiset.eq_replicate_card.mpr fun w hw => hu w ?_
    rw [Polynomial.eval₂_eq_eval_map]
    exact Polynomial.isRoot_of_mem_roots hw
  have hs := hp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hn,hc,he,Multiset.sum_replicate,nsmul_eq_mul] at hs
  rw [map_neg,map_mul,map_natCast,eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr hd) hl),hs]
  ring

theorem ratio_of_uniqueness [IsDomain R] (ι : ℂ →+* S) (g : R →+* S) (z : S) (h : X → R →+* ℂ) (f : X → ℂ)
    {A : Set X} (he : ∃ x ∈ A, RingHom.ker g ≤ RingHom.ker (h x))
    (hu : ∀ x ∈ A, ∀ w, (∀ q : Polynomial R, q.eval₂ g z = 0 → q.eval₂ (h x) w = 0) → w = f x) :
    ∃ a b : R, g b ≠ 0 ∧ ∀ x ∈ A, RingHom.ker g ≤ RingHom.ker (h x) → h x b ≠ 0 → f x = h x a / h x b := by
  letI : Algebra ℂ S := ι.toAlgebra
  letI : CharZero S := charZero_of_injective_algebraMap ι.injective
  have hk (x : X) (k : RingHom.ker g ≤ RingHom.ker (h x)) : RingHom.ker g ≤ RingHom.ker (ι.comp (h x)) := by
    intro t ht
    change ι (h x t) = 0
    rw [RingHom.mem_ker.mp (k ht),map_zero]
  have H (x : X) (hx : x ∈ A) (w : ℂ)
      (hh : ∀ q : Polynomial R, q.eval₂ g z = 0 → q.eval₂ (ι.comp (h x)) (ι w) = 0) : w = f x := by
    refine hu x hx w fun q hq => ?_
    have hr := hh q hq
    rwa [← Polynomial.hom_eval₂,map_eq_zero] at hr
  rcases one_step g z with hfree | ⟨q,hq,hc,hr⟩
  · obtain ⟨x,hx,hx'⟩ := he
    exact (zero_ne_one ((H x hx 0 (hfree _ (hk x hx') _)).trans (H x hx 1 (hfree _ (hk x hx') _)).symm)).elim
  have hd : q.natDegree ≠ 0 := by
    intro hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.eval₂_C] at hq
    exact hc (by simpa only [Polynomial.leadingCoeff,hd] using hq)
  refine ⟨-q.nextCoeff,q.natDegree * q.leadingCoeff,?_,fun x hx k hb => ?_⟩
  · rw [map_mul,map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd) hc
  rw [map_mul] at hb
  have hl := right_ne_zero_of_mul hb
  refine value_of_unique_root q (h x) (f x) hd hl fun w hw => H x hx w ?_
  apply hr _ (hk x k) (ι w) ((map_ne_zero ι).mpr hl)
  rw [← Polynomial.hom_eval₂,hw,map_zero]

end ZilberPink.Specialization
