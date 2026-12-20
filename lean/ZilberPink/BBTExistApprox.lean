import ZilberPink.AlgebraicLocalGenerators

/-!
# Polynomial approximation modulo powers of a maximal ideal
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial Set IsLocalRing
noncomputable section

private theorem polynomial_approx {R : Type} [CommRing R] [Algebra ℂ R] {d : ℕ}
    (g : Fin d → R) (I : Ideal R) (h : I = Ideal.span (range g))
    (hc : ∀ a : R, ∃ t : ℂ, a - algebraMap ℂ R t ∈ I) (a : R) (k : ℕ) :
    ∃ p : Pol d, p.totalDegree ≤ k ∧ a - aeval g p ∈ I^(k+1) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨t,ht⟩ := hc a
    exact ⟨C t,by simp,by simpa using ht⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := hc a
    rw [h] at ht
    obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp ht
    choose q hq he using fun i => ih (v i)
    let p : Pol d := C t + ∑ i, q i * X i
    have hp : p.totalDegree ≤ k+1 := by
      apply (totalDegree_add _ _).trans
      refine max_le (by simp) (totalDegree_finsetSum_le ?_)
      intro i _
      exact (totalDegree_mul _ _).trans (by simpa using Nat.add_le_add_right (hq i) 1)
    refine ⟨p,hp,?_⟩
    rw [pow_succ]
    simp only [p,map_add,aeval_C,map_sum,map_mul,aeval_X,sub_add_eq_sub_sub,← hv,smul_eq_mul,
      ← Finset.sum_sub_distrib,← sub_mul]
    exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_mul (he i) (h.symm ▸ Ideal.subset_span (mem_range_self i)))

variable {n d : ℕ} {P : Spec n} {x : Vec n} {hx : x ∈ locus P} {g : Fin d → Coord P}

theorem LocalGenerators.approx (h : LocalGenerators P hx g) (a : Coord P) (k : ℕ) :
    ∃ p : Pol d, p.totalDegree ≤ k ∧ algebraMap (Coord P) (Local P hx) (a - aeval g p) ∈
      (maximalIdeal (Local P hx))^(k+1) := by
  let I := pointIdeal P hx
  let R := Local P hx
  let m := maximalIdeal R
  let f := algebraMap (Coord P) R
  have hm : I.map f = m := Localization.AtPrime.map_eq_maximalIdeal
  have he : m = Ideal.span (range (f ∘ g)) := by
    rw [range_comp,← Ideal.map_span,← hm]
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.mpr fun v hv => ?_
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl R _ v).mpr (h.2 v hv)
    exact Ideal.map_mono (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h.1 i))
  have hc (u : R) : ∃ t : ℂ, u - algebraMap ℂ R t ∈ m := by
    obtain ⟨⟨a',b⟩,hab⟩ := IsLocalization.surj I.primeCompl u
    let t := character P hx a' / character P hx b.val
    have hb : character P hx b.val ≠ 0 := b.property
    have hv : a' - algebraMap ℂ (Coord P) t * b.val ∈ I := by
      change character P hx _ = 0
      simp [hb,t]
    refine ⟨t,(m.mul_unit_mem_iff_mem (IsLocalization.map_units R b)).mp ?_⟩
    rw [sub_mul,hab,IsScalarTower.algebraMap_apply ℂ (Coord P) R,← map_mul,← map_sub,← hm]
    exact Ideal.mem_map_of_mem f hv
  obtain ⟨p,hp,hv⟩ := polynomial_approx (f ∘ g) m he hc (f a) k
  refine ⟨p,hp,?_⟩
  rw [map_sub]
  change f a - (IsScalarTower.toAlgHom ℂ (Coord P) R) (aeval g p) ∈ _
  rw [MvPolynomial.comp_aeval_apply]
  exact hv

end
end ZilberPink.PrimeChart
