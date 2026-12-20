import ZilberPink.CuspBalanceTwist
import ZilberPink.PlaneBracketInverse
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Bounded elimination of the outer variable in the tangency test
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

private theorem coprime_over_field {L : Type} [Field L] {p q : Polynomial L}
    (h : Irreducible p) (hn : ¬ p ∣ q) : IsCoprime p q := h.coprime_iff_not_dvd.mpr hn

theorem resultant_nonzero {P R : Bivar} (hi : Irreducible P) (hp : 0 < P.natDegree) (hs : ¬ P ∣ R) :
    P.resultant R ≠ 0 := by
  let K := FractionRing (Polynomial ℂ)
  let φ := algebraMap (Polynomial ℂ) K
  have hu := hi.isPrimitive hp.ne'
  have hk : Irreducible (P.map φ) := hu.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hn : ¬ P.map φ ∣ R.map φ := by
    intro h
    have hr : R.content ≠ 0 := fun he => hs (by rw [R.eq_C_content_mul_primPart,he,map_zero,zero_mul];exact dvd_zero _)
    have ht : IsUnit (C (φ R.content)) :=
      (isUnit_iff_ne_zero.mpr (fun he => hr (hφ (he.trans (map_zero φ).symm)))).map C
    rw [R.eq_C_content_mul_primPart,Polynomial.map_mul,map_C] at h
    have hh := (hk.prime.dvd_mul.mp h).resolve_left (fun he => hk.not_isUnit (isUnit_of_dvd_unit he ht))
    exact hs ((hu.dvd_of_fraction_map_dvd_fraction_map R.isPrimitive_primPart hh).trans R.primPart_dvd)
  have he := resultant_ne_zero (P.map φ) (R.map φ) (coprime_over_field hk hn)
  have hd (Q : Bivar) : (Q.map φ).natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _
  rw [hd,hd,resultant_map_map] at he
  exact fun hz => he (by rw [hz,map_zero])

theorem degree_resultant (P R : Bivar) {n : ℕ} (hp : innerDegree P ≤ n) (hr : innerDegree R ≤ n) :
    (P.resultant R).natDegree ≤ (P.natDegree + R.natDegree)*n := by
  have h : Coordinates.PlaneFlag.DegreeLE (sylvester P R P.natDegree R.natDegree) n := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
      split_ifs
      · exact (degree_le_inner ..).trans hr
      · simp
    | right j =>
      simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
      split_ifs
      · exact (degree_le_inner ..).trans hp
      · simp
  exact h.det
end
end ZilberPink.Schneider
