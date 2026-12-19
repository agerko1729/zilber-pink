import ZilberPink.OCBasis
import ZilberPink.EquationsDescent

/-!
# A closed subset with countably many arithmetic conjugates

A minimal separating set of coordinates determines unique
normalized spanning vectors. Each coordinate of these
vectors has at most as many conjugates as the subspace.
-/

namespace ZilberPink

open Set

private theorem countable_of_factors {A B C : Type} (f : A → B) (g : A → C)
    (hg : (range g).Countable) (hf : ∀ a b, g a = g b → f a = f b) : (range f).Countable := by
  letI := hg.to_subtype
  choose T hT using fun y : range g => y.property
  refine (countable_range (f ∘ T)).mono ?_
  rintro _ ⟨a,rfl⟩
  let y : range g := ⟨g a,a,rfl⟩
  exact ⟨y,hf _ _ (hT y)⟩

theorem span_algebraic_of_countable_orbit {I : Type} [Finite I] (U : Submodule ℂ (I → ℂ))
    (hU : (range (fun σ : ArithmeticAut => (fun v : I → ℂ => σ ∘ v) '' (U : Set (I → ℂ)))).Countable) :
    Submodule.span ℂ {v | v ∈ U ∧ ∀ i, IsAlgebraic ℚ (v i)} = U := by
  classical
  letI := Fintype.ofFinite I
  let P := fun (J : Finset I) => ∀ v ∈ U, (∀ i ∈ J, v i = 0) → v = 0
  have hp : P Finset.univ := fun _ _ hv => funext fun i => hv i (Finset.mem_univ _)
  let A := Finset.univ.filter P
  obtain ⟨J,hJ,hm⟩ := A.exists_min_image Finset.card ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  have hj := (Finset.mem_filter.mp hJ).2
  have he (i : J) : ∃ v ∈ U, ∀ j : J, v j = if j = i then 1 else 0 := by
    have hn : ¬ P (J.erase i.val) := fun ht =>
      (Finset.card_lt_card (Finset.erase_ssubset i.property)).not_ge
        (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))
    unfold P at hn
    push Not at hn
    obtain ⟨v,hv,hh,hn⟩ := hn
    have hv' : v i ≠ 0 := by
      intro h
      apply hn
      apply hj v hv
      intro k hk
      by_cases e : k = i.val
      · exact e ▸ h
      exact hh k (Finset.mem_erase.mpr ⟨e,hk⟩)
    refine ⟨(v i)⁻¹ • v,U.smul_mem _ hv,fun j => ?_⟩
    split_ifs with e
    · subst j
      exact inv_mul_cancel₀ hv'
    simp [hh j.val (Finset.mem_erase.mpr ⟨fun h => e (Subtype.ext h),j.property⟩)]
  choose v hv he using he
  let W := Submodule.span ℂ {v | v ∈ U ∧ ∀ i, IsAlgebraic ℚ (v i)}
  have hle : W ≤ U := Submodule.span_le.mpr fun _ h => h.1
  have ha (i : J) : v i ∈ W := by
    refine Submodule.subset_span ⟨hv i,fun k => algebraic_of_countable_orbit ?_⟩
    apply countable_of_factors _ _ hU
    intro σ τ hh
    have h' : σ ∘ v i ∈ (fun a : I → ℂ => τ ∘ a) '' (U : Set (I → ℂ)) := hh ▸ ⟨_,hv i,rfl⟩
    obtain ⟨w,hw,hh'⟩ := h'
    have hw' : w = v i := sub_eq_zero.mp (hj _ (U.sub_mem hw (hv i)) (by
      intro b hb
      let j : J := ⟨b,hb⟩
      change w j - v i j = 0
      apply sub_eq_zero.mpr
      apply τ.injective
      have hc : τ (w j) = σ (v i j) := congrFun hh' j
      rw [hc,he]
      split_ifs <;> simp))
    rw [hw'] at hh'
    exact (congrFun hh' k).symm
  refine le_antisymm hle fun x hx => ?_
  let y := ∑ j : J, x j • v j
  have hy : y ∈ W := W.sum_mem fun j _ => W.smul_mem _ (ha j)
  have hxy : x = y := sub_eq_zero.mp (hj _ (U.sub_mem hx (hle hy)) (by
    intro b hb
    let i : J := ⟨b,hb⟩
    change x i - y i = 0
    simp [y,Finset.sum_apply,he,mul_ite]))
  exact hxy.symm ▸ hy

namespace Coordinates.ProjectiveModel.StableOverAlgebraics

theorem definedOverAlgebraics_of_countable_orbit {X : Type} [TopologicalSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (h : M.StableOverAlgebraics) {Z : Set X} (hZ : IsClosed Z)
    (hf : (range (fun σ : ArithmeticAut => h.act σ '' Z)).Countable) :
    Chow.DefinedOverAlgebraics M.chow Z := by
  apply M.definedOverAlgebraics_of_span hZ
  intro S d hs
  apply span_algebraic_of_countable_orbit
  apply (hf.image (fun A => (M.vanishingSpace S A : Set (S → ℂ)))).mono
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,⟨σ,rfl⟩,(h.image_vanishingSpace σ hs Z).symm⟩

end Coordinates.ProjectiveModel.StableOverAlgebraics
end ZilberPink
