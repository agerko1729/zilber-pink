import ZilberPink.PeriodRationalProjection

/-!
# Constructible sums over finite fibers

Quantify over all injective enumerations of the fiber up to
a given length. The sum of a polynomial on an enumeration
does not depend on its ordering.
-/

namespace ZilberPink.AffineTest

open Set MvPolynomial

variable {I J K : Type} [Finite I] [Finite J] [Finite K]

omit [Finite I] [Finite J] [Finite K] in
theorem Expression.join {f : (K → ℂ) → I → ℂ} {g : (K → ℂ) → J → ℂ}
    (hf : ∀ i, Expression (fun x => f x i)) (hg : ∀ j, Expression (fun x => g x j)) (a : I ⊕ J) :
    Expression (fun x => Sum.elim (f x) (g x) a) := by
  cases a with
  | inl i => exact hf i
  | inr j => exact hg j

variable {S : Set (I ⊕ J → ℂ)}

def fiber (S : Set (I ⊕ J → ℂ)) (x : I → ℂ) : Set (J → ℂ) := {y | Sum.elim x y ∈ S}

omit [Finite I] in
private theorem Test.enumeration (hS : Test S) {n : ℕ} {f : (K → ℂ) → I → ℂ}
    {g : (K → ℂ) → Fin n → J → ℂ} (hf : ∀ i, Expression (fun x => f x i))
    (hg : ∀ i j, Expression (fun x => g x i j)) :
    Test {x | Function.Injective (g x) ∧ range (g x) = fiber S (f x)} := by
  classical
  have hi (a b : Fin n) : Test {x | g x a = g x b → a = b} := by
    by_cases he : a = b
    · exact ⟨univ,.univ,fun _ => iff_of_true (fun _ => he) (mem_univ _)⟩
    convert (Test.tuple_eq (hg a) (hg b)).compl using 1
    ext x
    exact ⟨fun h hh => he (h hh),fun h hh => (h hh).elim⟩
  have hinj : Test {x | Function.Injective (g x)} := Test.forall' fun a => Test.forall' (hi a)
  have hsub : Test {x | ∀ i, g x i ∈ fiber S (f x)} :=
    Test.forall' fun i => hS.preimage (Expression.join hf (hg i))
  have hb : Test {x | ∀ y, y ∈ fiber S (f x) → ∃ i, g x i = y} := by
    apply Test.for_all
    have hleft : Test {z : K ⊕ J → ℂ | z ∘ Sum.inr ∈ fiber S (f (z ∘ Sum.inl))} := by
      apply hS.preimage (f := fun z => Sum.elim (f (z ∘ Sum.inl)) (z ∘ Sum.inr))
      refine Expression.join ?_ (fun j => Expression.proj (Sum.inr j : K ⊕ J))
      intro i
      obtain ⟨p,hp⟩ := hf i
      simp_rw [hp]
      exact Expression.polynomial (fun k => Expression.proj (Sum.inl k : K ⊕ J)) p
    have hright : Test {z : K ⊕ J → ℂ | ∃ i, g (z ∘ Sum.inl) i = z ∘ Sum.inr} := by
      refine Test.exists' fun i => Test.tuple_eq ?_ (fun j => Expression.proj (Sum.inr j : K ⊕ J))
      intro j
      obtain ⟨p,hp⟩ := hg i j
      simp_rw [hp]
      exact Expression.polynomial (fun k => Expression.proj (Sum.inl k : K ⊕ J)) p
    convert hleft.compl.union hright using 1
    ext z
    exact imp_iff_not_or
  convert hinj.inter (hsub.inter hb) using 1
  ext z
  exact and_congr_right fun _ => ⟨fun h => ⟨fun i => h.subset (mem_range_self i),h.symm.subset⟩,
    fun h => Subset.antisymm (range_subset_iff.mpr h.1) h.2⟩

def sumGraph (S : Set (I ⊕ J → ℂ)) (B : ℕ) (p : Poly J) : Set (I ⊕ Unit → ℂ) :=
  {x | ∃ n : Fin (B+1), ∃ g : Fin n.val → J → ℂ, Function.Injective g ∧
    range g = fiber S (x ∘ Sum.inl) ∧ x (.inr ()) = ∑ i, eval (g i) p}

theorem Test.sumGraph (hS : Test S) (B : ℕ) (p : Poly J) : Test (sumGraph S B p) := by
  apply Test.exists'
  intro n
  let Q := fun (x : I ⊕ Unit → ℂ) (u : Fin n.val × J → ℂ) =>
    Function.Injective (Function.curry u) ∧ range (Function.curry u) = fiber S (x ∘ Sum.inl) ∧
      x (.inr ()) = ∑ i, eval (Function.curry u i) p
  have h : Test {x | ∃ u, Q x u} := by
    apply Test.for_some
    let A := (I ⊕ Unit) ⊕ (Fin n.val × J)
    let f := fun (z : A → ℂ) (i : I) => z (.inl (.inl i))
    let g := fun (z : A → ℂ) i j => z (.inr (i,j))
    have hf (i) : Expression (fun z => f z i) := Expression.proj _
    have hg (i j) : Expression (fun z => g z i j) := Expression.proj _
    have he : Test {z | z (Sum.inl (Sum.inr ())) = ∑ i, eval (g z i) p} :=
      Test.eq (Expression.proj _) (Expression.sum fun i => Expression.polynomial (hg i) p)
    convert (hS.enumeration hf hg).inter he using 1
    ext x
    exact and_assoc.symm
  convert h using 1
  ext x
  exact ⟨fun ⟨g,hg⟩ => ⟨Function.uncurry g,hg⟩,fun ⟨g,hg⟩ => ⟨Function.curry g,hg⟩⟩

omit [Finite I] [Finite J] in
theorem sumGraph_iff (B : ℕ) (p : Poly J) {x : I → ℂ} (z : ℂ) (F : Finset (J → ℂ))
    (he : fiber S x = ↑F) (hF : F.card ≤ B) :
    Sum.elim x (fun _ : Unit => z) ∈ sumGraph S B p ↔ z = ∑ y ∈ F, eval y p := by
  classical
  change (∃ n : Fin (B+1), ∃ g : Fin n.val → J → ℂ, Function.Injective g ∧
    range g = fiber S x ∧ z = ∑ i, eval (g i) p) ↔ _
  rw [he]
  have hs (n : Fin (B+1)) (g : Fin n.val → J → ℂ) (hi : Function.Injective g) (hg : range g = ↑F) :
      (∑ y ∈ F, eval y p) = ∑ i, eval (g i) p := by
    have he : Finset.univ.image g = F := Finset.coe_injective (by simpa using hg)
    rw [← he,Finset.sum_image hi.injOn]
  constructor
  · rintro ⟨n,g,hi,hg,rfl⟩
    exact (hs n g hi hg).symm
  let n : Fin (B+1) := ⟨Fintype.card F,by simpa using Nat.lt_succ_of_le hF⟩
  let g := (Subtype.val : F → (J → ℂ)) ∘ (Fintype.equivFin F).symm
  have hi : Function.Injective g := Subtype.val_injective.comp (Fintype.equivFin F).symm.injective
  have hg : range g = ↑F := (Fintype.equivFin F).symm.surjective.range_comp _ |>.trans Subtype.range_coe
  exact fun h => ⟨n,g,hi,hg,h.trans (hs n g hi hg)⟩

end ZilberPink.AffineTest
