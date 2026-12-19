import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Data.Multiset.Powerset

/-!
# Presentations of modules killed by one polynomial
-/

namespace ZilberPink.Scott

open Module Function Set Submodule.IsPrincipal UniqueFactorizationMonoid

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem finite_ideals [NormalizationMonoid R] {q : R} (hq : q ≠ 0) :
    {I : Ideal R | q ∈ I}.Finite := by
  classical
  let S := (normalizedFactors q).powerset.toFinset
  refine (S.finite_toSet.image (fun s => Ideal.span {s.prod})).subset ?_
  intro I hI
  have hd := (mem_iff_generator_dvd I).mp hI
  have hn := ne_zero_of_dvd_ne_zero hq hd
  refine ⟨normalizedFactors (generator I),?_,?_⟩
  · exact Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
      ((dvd_iff_normalizedFactors_le_normalizedFactors hn hq).mp hd))
  ext x
  rw [Ideal.mem_span_singleton,mem_iff_generator_dvd I]
  exact (prod_normalizedFactors hn).dvd_iff_dvd_left

variable {r : ℕ} {M : Type} [AddCommGroup M] [Module R M]

theorem diagonal_presentation (F : (Fin r → R) →ₗ[R] M) (hf : Surjective F)
    (q : R) (hq : ∀ x : M, q • x = 0) :
    ∃ (J : Fin r → {I : Ideal R // q ∈ I}) (G : (Fin r → R) →ₗ[R] M),
      Surjective G ∧ ∀ x, x ∈ G.ker ↔ ∀ i, x i ∈ (J i).val := by
  classical
  obtain ⟨n,D⟩ := F.ker.smithNormalForm (Pi.basisFun R (Fin r))
  let b := D.bM
  let J (i : Fin r) : Ideal R := F.ker.comap (LinearMap.toSpanSingleton R _ (b i))
  have hJ (i : Fin r) : q ∈ J i := by
    change F (q • b i) = 0
    rw [map_smul,hq]
  refine ⟨fun i => ⟨J i,hJ i⟩,F.comp b.equivFun.symm.toLinearMap,hf.comp b.equivFun.symm.surjective,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := b.equivFun.surjective x
  change b.equivFun.symm (b.equivFun y) ∈ F.ker ↔ ∀ i, b.repr y i • b i ∈ F.ker
  rw [LinearEquiv.symm_apply_apply]
  constructor
  · intro hy i
    by_cases hi : i ∈ range D.f
    · obtain ⟨j,rfl⟩ := hi
      have hh := D.repr_apply_embedding_eq_repr_smul ⟨y,hy⟩ (i := j)
      change b.repr y (D.f j) = _ at hh
      rw [hh,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm,mul_smul,← D.snf]
      exact F.ker.smul_mem _ (D.bN j).property
    have hh := D.repr_eq_zero_of_notMem_range ⟨y,hy⟩ hi
    change b.repr y i = 0 at hh
    rw [hh,zero_smul]
    exact F.ker.zero_mem
  intro h
  rw [← b.sum_repr y]
  exact F.ker.sum_mem (fun i _ => h i)

end ZilberPink.Scott
