import ZilberPink.OrbitSpecialization
import ZilberPink.PeriodRationalProjection
import ZilberPink.RationalEquations

/-!
# Specializing an invariant constructible condition

Move the center by an arithmetic automorphism to maximize the
number of nonzero polynomial tests. After pulling back the tests,
each zero test times the product of the nonzero tests vanishes
on the whole orbit. Thus the test outcomes persist on a germ of
the specialization locus.
-/

namespace ZilberPink.AffineTest

open MvPolynomial Set Filter
open scoped Topology

private theorem Test.finite_tests {I : Type} {S : Set (I → ℂ)} (h : Test S) :
    ∃ F : Finset (Poly I), ∀ x ∈ S, ∀ y, (∀ p ∈ F, eval x p = 0 ↔ eval y p = 0) → y ∈ S := by
  classical
  obtain ⟨D,hD⟩ := h.basic
  let F := D.biUnion fun d => insert d.f (Finset.univ.image d.g)
  refine ⟨F,fun x hx y he => ?_⟩
  obtain ⟨d,hd,hg,hf⟩ := (hD x).mp hx
  have h₁ : d.f ∈ F := Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_insert_self ..⟩
  have h₂ (i) : d.g i ∈ F := Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  exact (hD y).mpr ⟨d,hd,fun i => (he _ (h₂ i)).mp (hg i),fun hn => hf ((he _ h₁).mpr hn)⟩

theorem Test.eventually_specializes {n : ℕ} {S : Set (Fin n → ℂ)} (h : Test S)
    (hs : ∀ σ : ArithmeticAut, ∀ x ∈ S, σ ∘ x ∈ S) {x : Fin n → ℂ} (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, Specialization.Specializes x y → y ∈ S := by
  classical
  obtain ⟨F,hF⟩ := h.finite_tests
  let D (x : Fin n → ℂ) := F.filter fun p => eval x p ≠ 0
  let m (σ : ArithmeticAut) := (D (σ ∘ x)).card
  have hm : (range m).Finite := (finite_Iic F.card).subset (by
    rintro _ ⟨σ,rfl⟩; exact Finset.card_filter_le _ _)
  obtain ⟨_,⟨σ,rfl⟩,hσ⟩ := exists_max_image (range m) id hm (range_nonempty m)
  let pull (p : Poly (Fin n)) := p.map σ.symm.toRingHom
  have he (y : Fin n → ℂ) (p) : eval (σ ∘ y) p = 0 ↔ eval y (pull p) = 0 := by
    have hd : eval (σ ∘ y) p = σ (eval y (pull p)) :=
      RationalEquations.eval_comp_aut σ.toRingEquiv y p
    rw [hd,map_eq_zero]
  let q := ∏ p ∈ D (σ ∘ x), pull p
  have hq (y) : eval y q ≠ 0 ↔ D (σ ∘ x) ⊆ D (σ ∘ y) := by
    rw [show eval y q = ∏ p ∈ D (σ ∘ x), eval y (pull p) from map_prod _ _ _,Finset.prod_ne_zero_iff]
    exact ⟨fun h p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(he y p).not.mpr (h p hp)⟩,
      fun h p hp => (he y p).not.mp (Finset.mem_filter.mp (h hp)).2⟩
  have hn : eval x q ≠ 0 := (hq x).mpr Finset.Subset.rfl
  filter_upwards [q.continuous_eval.continuousAt.eventually_ne hn] with y hy hxy
  have hv : σ ∘ y ∈ S := by
    refine hF _ (hs σ _ hx) _ fun p hp => ⟨fun ha => ?_,fun hb => ?_⟩
    · have ht : eval y (q * pull p) = 0 := by
        refine Specialization.eval_zero_of_conjugates hxy fun τ => ?_
        rw [map_mul]
        by_cases h₀ : eval (τ ∘ x) q = 0
        · rw [h₀,zero_mul]
        have ee : D (σ ∘ x) = D (σ ∘ (τ ∘ x)) :=
          Finset.eq_of_subset_of_card_le ((hq _).mp h₀) (hσ _ (mem_range_self (τ.trans σ)))
        have h₁ : eval (σ ∘ (τ ∘ x)) p = 0 := by
          by_contra h₂
          have h₃ : p ∈ D (σ ∘ (τ ∘ x)) := Finset.mem_filter.mpr ⟨hp,h₂⟩
          rw [← ee] at h₃
          exact (Finset.mem_filter.mp h₃).2 ha
        rw [(he _ p).mp h₁,mul_zero]
      rw [map_mul] at ht
      exact (he y p).mpr ((mul_eq_zero.mp ht).resolve_left hy)
    · by_contra hn
      exact (Finset.mem_filter.mp ((hq y).mp hy (Finset.mem_filter.mpr ⟨hp,hn⟩))).2 hb
  have hi : σ.symm ∘ (σ ∘ y) = y := funext fun i => σ.symm_apply_apply _
  exact hi ▸ hs σ.symm _ hv

end ZilberPink.AffineTest
