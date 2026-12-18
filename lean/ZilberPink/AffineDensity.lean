import Mathlib.RingTheory.NoetherNormalization
import ZilberPink.NearbyLift
import ZilberPink.PrimeChartLocus

/-!
# Classical density of principal opens in an affine prime locus

Apply Noether normalization to the coordinate algebra. A polynomial
outside the prime gives a nonzero base test. Lifting nearby base
points avoids that polynomial even at singular centers.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n : ℕ} (P : Spec n)

abbrev Coord (P : Spec n) := Pol n ⧸ P.asIdeal

noncomputable def coordMap : Pol n →ₐ[ℂ] Coord P := Ideal.Quotient.mkₐ ℂ P.asIdeal

noncomputable def coords : Fin n → Coord P := coordMap P ∘ MvPolynomial.X

theorem eval_coordMap (g : Coord P →ₐ[ℂ] ℂ) (p : Pol n) :
    MvPolynomial.eval (g ∘ coords P) p = g (coordMap P p) :=
  AlgHom.congr_fun (MvPolynomial.aeval_unique (g.comp (coordMap P))).symm p

theorem mem_locus_coords (g : Coord P →ₐ[ℂ] ℂ) : g ∘ coords P ∈ locus P := by
  intro p hp
  have hz : coordMap P p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  rw [eval_coordMap, hz, map_zero]

theorem exists_character {x : Vec n} (hx : x ∈ locus P) :
    ∃ g : Coord P →ₐ[ℂ] ℂ, g ∘ coords P = x := by
  let g := Ideal.Quotient.liftₐ P.asIdeal (MvPolynomial.aeval x) hx
  refine ⟨g, funext fun i => ?_⟩
  exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp P.asIdeal (MvPolynomial.aeval x) hx) (MvPolynomial.X i)).trans
    (MvPolynomial.aeval_X _ _)

/-- Every nonvanishing condition holds arbitrarily close to every
point of the prime locus, unless its polynomial lies in the prime. -/
theorem frequently_mem_locus_ne {x : Vec n} (hx : x ∈ locus P) {p : Pol n} (hp : p ∉ P.asIdeal) :
    ∃ᶠ v in 𝓝 x, v ∈ locus P ∧ MvPolynomial.eval v p ≠ 0 := by
  obtain ⟨d, _, f, hi, hint⟩ := exists_integral_inj_algHom_of_quotient P.asIdeal P.isPrime.ne_top
  algebraize [f.toRingHom]
  letI : FaithfulSMul (Pol d) (Coord P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Algebra.IsIntegral (Pol d) (Coord P) := ⟨hint⟩
  obtain ⟨g, rfl⟩ := exists_character P hx
  have hn : coordMap P p ≠ 0 := fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  apply (frequently_point_ne (d := d) (coords P) hn g).mono
  rintro _ ⟨h, rfl, he⟩
  exact ⟨mem_locus_coords P h, (eval_coordMap P h p).symm ▸ he⟩

end ZilberPink.PrimeChart
