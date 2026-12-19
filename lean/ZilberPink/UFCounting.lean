import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.FractionRing
import ZilberPink.PrimeChartDefs
import ZilberPink.FiniteProjection

/-!
# Counting components over a common projected prime

Over the fraction field of the projected coordinate ring each
prime gives a prime of a univariate polynomial ring. Contraction
recovers the original prime. A polynomial of degree d with
nonvanishing leading coefficient belongs to at most d pairwise
incomparable primes above the given one.
-/

namespace ZilberPink.PrimeChart

open Function

private theorem count_primes {I K : Type} [Field K] (J : I → Ideal (Polynomial K))
    (hp : ∀ i, (J i).IsPrime) (hi : ∀ i j, i ≠ j → ¬ J i ≤ J j)
    (F : Finset I) (f : Polynomial K) (hn : f ≠ 0) (hf : ∀ i ∈ F, f ∈ J i) :
    F.card ≤ f.natDegree := by
  classical
  induction F using Finset.induction_on generalizing f with
  | empty => simp
  | insert i F hn' ih =>
    let g := Submodule.IsPrincipal.generator (J i)
    obtain ⟨h, he⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd (J i)).mp (hf i (by simp))
    change f = g * h at he
    have hg : g ≠ 0 := left_ne_zero_of_mul (he ▸ hn)
    have hh : h ≠ 0 := right_ne_zero_of_mul (he ▸ hn)
    have hd : 0 < g.natDegree := by
      by_contra! h₀
      have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h₀)
      have hunit : IsUnit g := by
        rw [hc]
        apply IsUnit.map Polynomial.C
        exact isUnit_iff_ne_zero.mpr (fun hz => hg (hc.trans (by rw [hz, map_zero])))
      exact (hp i).ne_top ((J i).eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem _) hunit)
    have hm : ∀ j ∈ F, h ∈ J j := by
      intro j hj
      have hne : i ≠ j := fun heq => hn' (heq.symm ▸ hj)
      have hng : g ∉ J j := by
        intro hjg
        apply hi i j hne
        rw [← Ideal.span_singleton_generator (J i)]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hjg)
      exact ((hp j).mem_or_mem (he ▸ hf j (Finset.mem_insert_of_mem hj))).resolve_left hng
    have h' := ih h hh hm
    rw [Finset.card_insert_of_notMem hn', he, Polynomial.natDegree_mul hg hh]
    omega

variable {n : ℕ}

private abbrev Res (P : Spec n) := FractionRing (Pol n ⧸ P.asIdeal)

private noncomputable def res (P : Spec n) : Pol n →+* Res P :=
  (algebraMap (Pol n ⧸ P.asIdeal) (Res P)).comp (Ideal.Quotient.mk P.asIdeal)

private theorem res_eq_zero (P : Spec n) (a : Pol n) : res P a = 0 ↔ a ∈ P.asIdeal := by
  rw [res, RingHom.comp_apply, ← map_zero (algebraMap (Pol n ⧸ P.asIdeal) (Res P)),
    (IsFractionRing.injective _ _).eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem extends_res (T : Spec n) {L : Type} [Field L] (g : Pol n →+* L)
    (hker : RingHom.ker g = T.asIdeal) : ∃ ι : Res T →+* L, ι.comp (res T) = g := by
  have hz (a : Pol n) (ha : a ∈ T.asIdeal) : g a = 0 := hker.ge ha
  let ψ := Ideal.Quotient.lift T.asIdeal g hz
  have hi : Injective ψ := RingHom.lift_injective_of_ker_le_ideal _ hz hker.le
  let ι : Res T →+* L := IsFractionRing.lift hi
  have he : ι.comp (res T) = g := by
    apply RingHom.ext
    intro a
    change IsFractionRing.lift (K := Res T) hi (algebraMap _ (Res T) (Ideal.Quotient.mk T.asIdeal a)) = g a
    rw [IsFractionRing.lift_algebraMap]
    rfl
  exact ⟨ι, he⟩

private theorem exists_over_prime (Z : Spec (n + 1)) (T : Spec n) (ht : tail Z = T) :
    ∃ J : Ideal (Polynomial (Res T)), J.IsPrime ∧ ∀ f : Polynomial (Pol n),
      f.map (res T) ∈ J ↔ (MvPolynomial.finSuccEquiv ℂ n).symm f ∈ Z.asIdeal := by
  let e := MvPolynomial.finSuccEquiv ℂ n
  let q := (res Z).comp e.symm.toRingHom
  let g := q.comp Polynomial.C
  have hker : RingHom.ker g = T.asIdeal := by
    ext a
    rw [← ht]
    exact res_eq_zero Z _
  obtain ⟨ι, he⟩ := extends_res T g hker
  let φ := Polynomial.eval₂RingHom ι (q Polynomial.X)
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime φ, fun f => ?_⟩
  change (f.map (res T)).eval₂ ι (q Polynomial.X) = 0 ↔ _
  rw [Polynomial.eval₂_map, he]
  change f.eval₂ (q.comp Polynomial.C) (q Polynomial.X) = 0 ↔ _
  rw [← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
  exact res_eq_zero Z (e.symm f)

theorem card_le_natDegree_of_tail (F : Finset (Spec (n + 1))) (T : Spec n) (f : Polynomial (Pol n))
    (hi : ∀ Z ∈ F, ∀ Z' ∈ F, Z ≠ Z' → ¬ Z.asIdeal ≤ Z'.asIdeal)
    (ht : ∀ Z ∈ F, tail Z = T) (hl : f.leadingCoeff ∉ T.asIdeal)
    (hf : ∀ Z ∈ F, (MvPolynomial.finSuccEquiv ℂ n).symm f ∈ Z.asIdeal) :
    F.card ≤ f.natDegree := by
  classical
  choose J hp hJ using fun Z : ↥F => exists_over_prime Z.val T (ht _ Z.property)
  have hj (i j : ↥F) (hij : i ≠ j) (h : J i ≤ J j) : False := by
    apply hi i i.property j j.property (fun he => hij (Subtype.ext he))
    intro g hg
    let e := MvPolynomial.finSuccEquiv ℂ n
    rw [← e.symm_apply_apply g] at hg ⊢
    exact (hJ j _).mp (h ((hJ i _).mpr hg))
  have hn : f.map (res T) ≠ 0 := by
    intro he
    apply hl
    apply (res_eq_zero _ _).mp
    change res T (f.coeff f.natDegree) = 0
    rw [← Polynomial.coeff_map, he, Polynomial.coeff_zero]
  have h := count_primes J hp hj Finset.univ _ hn (fun i _ => (hJ i _).mpr (hf _ i.property))
  simpa using h.trans (Polynomial.natDegree_map_le ..)

end ZilberPink.PrimeChart
