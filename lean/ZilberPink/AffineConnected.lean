import ZilberPink.SelectedPolynomial

/-!
# Classical connectedness of a principal open in an irreducible variety

Suppose the open admits a separation. Choose a regular function
separating one point from the opposite piece in its finite fiber.
The product over its values on the opposite piece yields a new
regular function vanishing there on generic fibers. It is nonzero
on some nearby fiber. This contradicts classical density.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n : ℕ}

theorem isPreconnected_locus_ne (P : Spec n) (p : Pol n) :
    IsPreconnected {x : Vec n | x ∈ locus P ∧ MvPolynomial.eval x p ≠ 0} := by
  rintro U V hu hv hsub ⟨x, ⟨hx, hx'⟩, hxU⟩ ⟨y, ⟨hy, _⟩, hyV⟩
  by_contra hbad
  obtain ⟨d, _, f, hi, hint⟩ := exists_integral_inj_algHom_of_quotient P.asIdeal P.isPrime.ne_top
  algebraize [f.toRingHom]
  letI : FaithfulSMul (Pol d) (Coord P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Algebra.IsIntegral (Pol d) (Coord P) := ⟨hint⟩
  obtain ⟨a, rfl⟩ := exists_character P hx
  obtain ⟨b, rfl⟩ := exists_character P hy
  obtain ⟨v, hb⟩ := exists_above (d := d) b
  obtain ⟨q, hsep⟩ := exists_separating_value P hv hb hyV
  have hp : coordMap P p ≠ 0 := fun he => hx' (by rw [eval_coordMap, he, map_zero])
  obtain ⟨r, hr, hr'⟩ := exists_base_test (d := d) hp
  obtain ⟨s, hs, hs'⟩ := exists_simple_test (d := d) (coordMap P q)
  let R := r * s
  have hR : R ≠ 0 := mul_ne_zero hr hs
  have hc (t : Vec d) (ht : MvPolynomial.eval t R ≠ 0) (g : Coord P →ₐ[ℂ] ℂ) (hg : Above g t) :
      g ∘ coords P ∈ U ↔ g ∘ coords P ∉ V := by
    rw [show R = r * s from rfl, map_mul, mul_ne_zero_iff] at ht
    have hm : g ∘ coords P ∈ locus P ∧ MvPolynomial.eval (g ∘ coords P) p ≠ 0 :=
      ⟨mem_locus_coords P g, (eval_coordMap P g p).symm ▸ hr' t g hg ht.1⟩
    exact ⟨fun hu hv => hbad ⟨_, hm, hu, hv⟩, (hsub hm).resolve_right⟩
  obtain ⟨c, hc'⟩ := exists_selected_polynomial P hu hv q hc fun t z ht hz =>
    hs' t z ((mul_ne_zero_iff.mp (show MvPolynomial.eval t r * MvPolynomial.eval t s ≠ 0 by
      rwa [← map_mul])).2) (selectedRoots_root P V q t z hz)
  obtain ⟨v', hv', k, hk, hk'⟩ := ((frequently_eval_ne hR v).and_eventually hsep).exists
  have hn : c ≠ 0 := fun he => hk' ((hc' v' hv' k hk).mp (by rw [he, map_zero]))
  obtain ⟨m, hm, hm'⟩ := exists_base_test (d := d) hn
  obtain ⟨w, ha⟩ := exists_above (d := d) a
  obtain ⟨w', hw, g, hg, hg'⟩ := ((frequently_eval_ne (mul_ne_zero hR hm) w).and_eventually
    (ha.near_lift (coords P) (hu.mem_nhds hxU))).exists
  rw [map_mul, mul_ne_zero_iff] at hw
  exact hm' w' g hg hw.2 ((hc' w' hw.1 g hg).mpr
    ((mem_selectedRoots P).mpr ⟨g, hg, (hc w' hw.1 g hg).mp hg', rfl⟩))

end ZilberPink.PrimeChart
