import ZilberPink.TestLineDegree
import ZilberPink.RiemannArithmeticPath

/-! Countability on algebraic fibers bounds every line fiber of an invariant constructible set. -/

namespace ZilberPink.AffineTest

open Set Function
noncomputable section

variable {I : Type} [Finite I] {S : Set (I ⊕ Unit → ℂ)}

def lineFiber (S : Set (I ⊕ Unit → ℂ)) (x : I → ℂ) : Set ℂ :=
  {z | Sum.elim x (fun _ => z) ∈ S}

private theorem no_cofinite (h : Test S)
    (hs : ∀ σ : ArithmeticAut, ∀ a ∈ S, σ ∘ a ∈ S)
    (ha : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (lineFiber S x).Countable)
    (x : I → ℂ) (E : Finset ℂ) : ∃ z, z ∉ E ∧ z ∉ lineFiber S x := by
  classical
  by_contra! hn
  let J := I ⊕ ↥E
  let T : Set (J → ℂ) := {y | ∀ z : Unit → ℂ, (∃ i : E, y (.inr i) = z ()) ∨ Sum.elim (y ∘ Sum.inl) z ∈ S}
  have hT : Test T := by
    apply Test.for_all
    have hl : Test {y : J ⊕ Unit → ℂ | ∃ i : E, y (.inl (.inr i)) = y (.inr ())} :=
      Test.exists' fun _ => Test.eq (Expression.proj _) (Expression.proj _)
    have hr : Test {y : J ⊕ Unit → ℂ | Sum.elim (fun i => y (.inl (.inl i))) (y ∘ Sum.inr) ∈ S} :=
      h.preimage (Expression.join (fun _ => Expression.proj _) (fun _ => Expression.proj _))
    exact hl.union hr
  have hy : Sum.elim x (fun i : E => i.val) ∈ T := by
    intro z
    by_cases he : z () ∈ E
    · exact .inl ⟨⟨_,he⟩,rfl⟩
    right
    exact hn (z ()) he
  have hu (σ : ArithmeticAut) (y : J → ℂ) (hy : y ∈ T) : σ ∘ y ∈ T := by
    intro z
    rcases hy (σ.symm ∘ z) with ⟨i,hi⟩|ht
    · exact .inl ⟨i,(congrArg σ hi).trans (σ.apply_symm_apply _)⟩
    right
    convert hs σ _ ht using 1
    funext k
    cases k <;> simp [comp_def]
  obtain ⟨y,hv,_⟩ := hT.exists_algebraic_path hu ⟨_,hy⟩
  have hj := ha (y.val ∘ Sum.inl) (fun i => hv (.inl i))
  have hc : (Set.univ : Set ℂ).Countable := by
    refine ((countable_range (y.val ∘ Sum.inr)).union hj).mono ?_
    exact fun z _ => y.property (fun _ => z)
  exact Set.not_countable_univ (α:=ℝ) (hc.preimage Complex.ofReal_injective)

theorem Test.uniform_line_fibers (h : Test S)
    (hs : ∀ σ : ArithmeticAut, ∀ a ∈ S, σ ∘ a ∈ S)
    (ha : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (lineFiber S x).Countable) :
    ∃ d : ℕ, ∀ x, (lineFiber S x).Finite ∧ (lineFiber S x).ncard ≤ d := by
  classical
  obtain ⟨F,hF⟩ := h.basic
  let P := F.biUnion (fun C => insert C.f (Finset.univ.image C.g))
  obtain ⟨d,hd⟩ := line_zeros P
  refine ⟨d,fun x => ?_⟩
  obtain ⟨E,hE,he⟩ := hd x
  obtain ⟨t,ht,ht'⟩ := no_cofinite h hs ha x E
  have hu : lineFiber S x ⊆ E := by
    intro u hu
    by_contra hm
    obtain ⟨C,hC,hg,hf⟩ := (hF _).mp hu
    have hf' : C.f ∈ P := Finset.mem_biUnion.mpr ⟨C,hC,Finset.mem_insert_self _ _⟩
    have hg' (i) : C.g i ∈ P := Finset.mem_biUnion.mpr ⟨C,hC,Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    exact ht' ((hF _).mpr ⟨C,hC,fun i => (he _ (hg' i) _ hm _ ht).mp (hg i),
      fun h' => hf ((he _ hf' _ hm _ ht).mpr h')⟩)
  exact ⟨E.finite_toSet.subset hu,(ncard_le_ncard hu E.finite_toSet).trans (by simpa using hE)⟩

end
end ZilberPink.AffineTest
