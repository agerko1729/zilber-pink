import ZilberPink.PeriodRationalConstructible

/-!
# Chevalley's theorem for constructible tests on complex points

After projection on prime spectra, an evaluation prime
can be lifted to an evaluation prime in the specified
constructible set. Use the Nullstellensatz in a basic
constructible piece containing a lift.
-/

namespace ZilberPink.AffineTest

open MvPolynomial Set Topology

variable {I J : Type}

theorem basic_iff (C : PrimeSpectrum.BasicConstructibleSetData (Poly I)) (x : I → ℂ) :
    prime x ∈ C.toSet ↔ (∀ i, eval x (C.g i) = 0) ∧ eval x C.f ≠ 0 := by
  simp only [PrimeSpectrum.BasicConstructibleSetData.toSet,mem_diff,PrimeSpectrum.mem_zeroLocus,
    range_subset_iff,singleton_subset_iff,SetLike.mem_coe,mem_prime]

theorem Test.basic {S : Set (I → ℂ)} (h : Test S) :
    ∃ F : PrimeSpectrum.ConstructibleSetData (Poly I), ∀ x, x ∈ S ↔
      ∃ C ∈ F, (∀ i, eval x (C.g i) = 0) ∧ eval x C.f ≠ 0 := by
  obtain ⟨T,hT,he⟩ := h
  obtain ⟨F,rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
  refine ⟨F,fun x => ?_⟩
  rw [he,PrimeSpectrum.ConstructibleSetData.toSet,mem_iUnion₂]
  simp only [basic_iff,exists_prop]

private theorem specializes [Finite I] {S : Set (Spectrum I)} (hS : IsConstructible S)
    {P : Spectrum I} (hP : P ∈ S) : ∃ y, prime y ∈ S ∧ P.asIdeal ≤ (prime y).asIdeal := by
  obtain ⟨F,rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hS
  obtain ⟨C,hC,hg,hf⟩ := mem_iUnion₂.mp hP
  have hn : C.f ∉ P.asIdeal := fun h => hf (singleton_subset_iff.mpr h)
  have hv : ∃ y ∈ MvPolynomial.zeroLocus ℂ P.asIdeal, eval y C.f ≠ 0 := by
    by_contra! h
    apply hn
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P.asIdeal]
    exact h
  obtain ⟨y,hy,hn⟩ := hv
  refine ⟨y,mem_iUnion₂.mpr ⟨C,hC,(basic_iff C y).mpr ⟨?_,hn⟩⟩,hy⟩
  exact fun i => hy _ (hg (mem_range_self i))

theorem Test.project [Finite I] [Finite J] {S : Set (I → ℂ)} (h : Test S) (j : J → I) :
    Test ((fun x => x ∘ j) '' S) := by
  obtain ⟨T,hT,he⟩ := h
  let φ := (rename (R := ℂ) j).toRingHom
  have hc : φ.comp (algebraMap ℂ (Poly J)) = algebraMap ℂ (Poly I) := by
    ext c : 1
    exact (rename j).commutes c
  have ht : φ.FiniteType := RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (Poly J))
    (by rw [hc]; exact RingHom.finiteType_algebraMap.mpr inferInstance)
  have hf := RingHom.FinitePresentation.of_finiteType.mp ht
  refine ⟨PrimeSpectrum.comap φ '' T,PrimeSpectrum.isConstructible_comap_image hf hT,fun x => ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨prime y,(he y).mp hy,PrimeSpectrum.ext ?_⟩
    ext p
    change eval y (rename j p) = 0 ↔ eval (y ∘ j) p = 0
    rw [eval_rename]
  rintro ⟨P,hP,hpx⟩
  obtain ⟨y,hy,hle⟩ := specializes hT hP
  refine ⟨y,(he y).mpr hy,funext fun i => ?_⟩
  have hx : X i - C (x i) ∈ (prime x).asIdeal := by simp [mem_prime]
  rw [← hpx] at hx
  have hu : eval y (rename j (X i - C (x i))) = 0 := hle hx
  simpa only [eval_rename,map_sub,eval_X,eval_C,sub_eq_zero] using hu

theorem Test.for_some [Finite I] [Finite J] {P : (I → ℂ) → (J → ℂ) → Prop}
    (h : Test {z : I ⊕ J → ℂ | P (z ∘ Sum.inl) (z ∘ Sum.inr)}) : Test {x | ∃ y, P x y} := by
  convert h.project Sum.inl using 1
  ext x
  exact ⟨fun ⟨y,hy⟩ => ⟨Sum.elim x y,hy,rfl⟩,fun ⟨z,hz,he⟩ => he ▸ ⟨_,hz⟩⟩

theorem Test.for_all [Finite I] [Finite J] {P : (I → ℂ) → (J → ℂ) → Prop}
    (h : Test {z : I ⊕ J → ℂ | P (z ∘ Sum.inl) (z ∘ Sum.inr)}) : Test {x | ∀ y, P x y} := by
  convert (Test.for_some (P := fun x y => ¬P x y) h.compl).compl using 1
  ext x
  simp only [mem_setOf_eq,mem_compl_iff,not_exists,not_not]

end ZilberPink.AffineTest
