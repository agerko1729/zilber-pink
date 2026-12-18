import ZilberPink.LimitLift
import ZilberPink.PointPathLift
import ZilberPink.SimpleFiber

/-!
# An arc from any point of a prime locus into a principal open

All coordinates have simple roots over a small punctured radial
segment. The lift extends continuously at the prescribed point
and stays inside any given neighborhood.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n : ℕ}

theorem exists_arc_ne (P : Spec n) {x : Vec n} (hx : x ∈ locus P) {p : Pol n} (hp : p ∉ P.asIdeal)
    {W : Set (Vec n)} (hw : W ∈ 𝓝 x) :
    ∃ u : ℝ → Vec n, ContinuousOn u (Icc 0 1) ∧ u 0 = x ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, u s ∈ W ∧ u s ∈ locus P ∧ MvPolynomial.eval (u s) p ≠ 0 := by
  obtain ⟨d, _, f, hi, hint⟩ := exists_integral_inj_algHom_of_quotient P.asIdeal P.isPrime.ne_top
  algebraize [f.toRingHom]
  letI : FaithfulSMul (Pol d) (Coord P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Algebra.IsIntegral (Pol d) (Coord P) := ⟨hint⟩
  obtain ⟨g, rfl⟩ := exists_character P hx
  have hn : coordMap P p ≠ 0 := fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨t, ht⟩ := exists_above (d := d) g
  obtain ⟨q, hq, hq'⟩ := exists_base_test (d := d) hn
  choose r hr hr' using fun i => exists_simple_test (d := d) (coords P i)
  let Q := q * ∏ i, r i
  have hQ : Q ≠ 0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr fun i _ => hr i)
  obtain ⟨U, V, hu, hv, hd, hxU, hW, hsep⟩ := exists_separating_opens P t _ hw
  have hl := ht.near_lift (coords P) (hu.mem_nhds hxU)
  have hsub (k : Coord P →ₐ[ℂ] ℂ) (hk : Above k t) : k ∘ coords P ∈ U ∪ V := by
    rcases hsep k hk with he | he
    · exact Or.inl (he.symm ▸ hxU)
    · exact Or.inr he
  have hupp := upper_lift P (hu.union hv) hsub
  obtain ⟨h, hh, he, hs⟩ := exists_radial_path t hQ (hl.and hupp)
  have hn' (s : ℝ) (hs' : s ∈ Ioc (0 : ℝ) 1) :
      MvPolynomial.eval (h s) q ≠ 0 ∧ ∀ i, MvPolynomial.eval (h s) (r i) ≠ 0 := by
    have hb := (hs s hs').2
    simp only [Q, map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const] at hb
    exact hb
  obtain ⟨k, hk, hkU⟩ := (hs 1 ⟨zero_lt_one, le_rfl⟩).1.1
  obtain ⟨u, hu', hu₁, huL⟩ := exists_point_on_Ioc P hh.continuousOn
    (fun s h i z => hr' i _ z ((hn' s h).2 i)) hk
  have huv (s : ℝ) (hs' : s ∈ Ioc (0 : ℝ) 1) : u s ∈ U ∪ V := by
    obtain ⟨k, hk, hk'⟩ := huL s hs'
    exact hk'.symm ▸ (hs s hs').1.2 k hk
  obtain ⟨w, hw', hw₀, hwU⟩ := extend_lift P hu hv hd hsep hh he hu' (hu₁.symm ▸ hkU) huv huL
  refine ⟨w, hw', hw₀, fun s hs => ⟨hW (hwU s hs).2, ?_⟩⟩
  obtain ⟨l, hl, hl'⟩ := huL s hs
  rw [(hwU s hs).1, hl', eval_coordMap]
  exact ⟨mem_locus_coords P l, hq' _ l hl (hn' s hs).1⟩

end ZilberPink.PrimeChart
