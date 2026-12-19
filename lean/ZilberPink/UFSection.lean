import ZilberPink.UFComponents
import ZilberPink.PrimeProjectionSection
import ZilberPink.PrimeChartHeight

/-!
# Components under one coordinate projection

Over a principal open of the source, a local section through
each point lifts the projected locus. A component of a fiber
meeting this open projects densely onto a component of the
contracted fiber.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter MvPolynomial Set
open scoped Topology

variable {n : ℕ} {A : Set (Vec n)} {P Q : Spec (n + 1)}

theorem affineZeroSet_tail (hA : AffineZeroSet A) : AffineZeroSet (Fin.tail ⁻¹' A) :=
  hA.preimage { toFun := Fin.tail, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem locus_tail_subset (hA : AffineZeroSet A) (h : locus P ⊆ Fin.tail ⁻¹' A) :
    locus (tail P) ⊆ A := by
  apply (locus_subset_zeroSet_iff hA).mpr
  intro p hp
  change (finSuccEquiv ℂ n).symm (Polynomial.C p) ∈ P.asIdeal
  apply (mem_prime_iff _ _).mpr
  intro x hx
  rw [← Fin.cons_self_tail x, eval_cons, Polynomial.eval₂_C]
  exact hp _ (h hx)

/-- The exceptional equation is independent of the fiber constraints. -/
theorem exists_tail_test (P : Spec (n + 1)) :
    ∃ d ∉ P.asIdeal, ∀ {A : Set (Vec n)}, AffineZeroSet A →
      ∀ {Q : Spec (n + 1)}, Q ∈ components (locus P ∩ Fin.tail ⁻¹' A) → d ∉ Q.asIdeal →
        tail Q ∈ components (locus (tail P) ∩ A) := by
  obtain ⟨d, hd, h⟩ := generic_section_tail P
  refine ⟨d, hd, fun {A} hA {Q} hQ hne => ?_⟩
  have hs := (AffineZeroSet.locus P).inter (affineZeroSet_tail hA)
  have ht := (AffineZeroSet.locus (tail P)).inter hA
  have hsub := ((mem_components_iff hs).mp hQ).1
  have ht' : locus (tail Q) ⊆ locus (tail P) ∩ A :=
    locus_tail_subset ht (fun _ hu => ⟨mem_tail (hsub hu).1, (hsub hu).2⟩)
  refine (mem_components_iff ht).mpr ⟨ht', fun R hR hle => ?_⟩
  obtain ⟨p, hp, hsep⟩ := component_separator hQ
  obtain ⟨u, hu, hdp⟩ := exists_eval_ne Q (Q.isPrime.mul_notMem hne hp)
  rw [map_mul, mul_ne_zero_iff] at hdp
  let x := Fin.tail u
  obtain ⟨g, hg, hg₀, he⟩ := h (u 0) x (by rw [Fin.cons_self_tail]; exact (hsub hu).1)
    (by rw [Fin.cons_self_tail]; exact hdp.1)
  let F : Vec n → Vec (n + 1) := fun y => Fin.cons (g y) y
  have hf : ContinuousAt F x := continuousAt_pi.mpr <|
    Fin.cases hg.continuousAt (fun i => (continuous_apply i).continuousAt)
  have hf₀ : F x = u := by simp only [F, hg₀, x, Fin.cons_self_tail]
  have hpe : ∀ᶠ y in 𝓝 x, eval (F y) p ≠ 0 :=
    (p.continuous_eval.continuousAt.comp hf).eventually_ne (by simpa only [Function.comp_apply, hf₀] using hdp.2)
  have hx : x ∈ locus R := locus_subset_iff.mpr hle (mem_tail hu)
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ locus R → y ∈ locus (tail Q) := by
    filter_upwards [he, hpe] with y hy hn hyR
    have hFy : F y ∈ locus Q := hsep (F y) ⟨hy (hR hyR).1, (hR hyR).2⟩ hn
    simpa only [F, Fin.tail_cons] using mem_tail hFy
  intro t ht
  by_contra hnot
  obtain ⟨y, ⟨hy, hne⟩, he⟩ := ((frequently_mem_locus_ne R hx hnot).and_eventually hnear).exists
  exact hne (he hy t ht)

theorem components_of_free (P : Spec (n + 1)) (hA : AffineZeroSet A)
    (h : ∀ (z : ℂ) (x : Vec n), x ∈ locus (tail P) → Fin.cons z x ∈ locus P) :
    components (locus P ∩ Fin.tail ⁻¹' A) ⊆ extend '' components (locus (tail P) ∩ A) := by
  intro Q hQ
  have hs := (AffineZeroSet.locus P).inter (affineZeroSet_tail hA)
  have ht := (AffineZeroSet.locus (tail P)).inter hA
  obtain ⟨hsub, hmax⟩ := (mem_components_iff hs).mp hQ
  have ht' : locus (tail Q) ⊆ locus (tail P) ∩ A :=
    locus_tail_subset ht (fun _ hu => ⟨mem_tail (hsub hu).1, (hsub hu).2⟩)
  obtain ⟨R, hR, hle⟩ := exists_component_of_subset ht ht'
  have hr : locus (extend R) ⊆ locus P ∩ Fin.tail ⁻¹' A := by
    intro x hx
    have he := mem_tail hx
    rw [tail_extend] at he
    have hm := ((mem_components_iff ht).mp hR).1 he
    exact ⟨by rw [← Fin.cons_self_tail x]; exact h _ _ hm.1, hm.2⟩
  have hle' := (extend_strictMono.monotone hle).trans (extend_tail_le Q)
  exact ⟨R, hR, le_antisymm hle' (hmax _ hr hle')⟩

end ZilberPink.PrimeChart
