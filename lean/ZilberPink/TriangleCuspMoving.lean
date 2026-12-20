import ZilberPink.TriangleCuspRemainder
import ZilberPink.TriangleCuspEquations

/-!
# Zariski non-density of curves with two varying modular coordinates
-/

namespace ZilberPink.Legendre.TriangleCusp

open Set Coordinates AffineLine Factors
noncomputable section
variable {S : ModelObj} {Y : Subvariety S.X}

theorem bounds_union {I : Type} [Finite I] {D : I → Set S.X}
    (h : ∀ i, IsClosed (D i) ∧ ¬ (Y : Set S.X) ⊆ D i) :
    IsClosed (⋃ i, D i) ∧ ¬ (Y : Set S.X) ⊆ ⋃ i, D i := by
  refine ⟨isClosed_iUnion_of_finite (fun i => (h i).1),fun he => ?_⟩
  obtain ⟨i,hi⟩ := Cover.one_member Y.isIrreducible D (fun i => (h i).1) (fun x hx => mem_iUnion.mp (he hx))
  exact (h i).2 hi

theorem bounds_join {D E : Set S.X} (hd : IsClosed D ∧ ¬ (Y : Set S.X) ⊆ D)
    (he : IsClosed E ∧ ¬ (Y : Set S.X) ⊆ E) :
    IsClosed (D ∪ E) ∧ ¬ (Y : Set S.X) ⊆ D ∪ E := by
  refine ⟨hd.1.union he.1,fun hu => ?_⟩
  obtain ⟨x,hx,h₁,h₂⟩ := Y.isIrreducible.2 _ _ hd.1.isOpen_compl he.1.isOpen_compl
    (not_subset.mp hd.2) (not_subset.mp he.2)
  exact (hu hx).elim h₁ h₂

def Moves {I : Type} (f : I → S.X → Space twice) (i : I) (Z : Subvariety S.X) : Prop :=
  ∀ c, ¬ (Z : Set S.X) ⊆ {x | jInvariant (coord (f i x)) = c}

variable {f : Fin 3 → S.X → Space twice} (hf : ∀ i, S.M.RegularInCharts line.M (f i))
include hf

theorem bounds_along_two (hy : sdim Y ≤ 2) (h₂ : Moves f 2 Y)
    (hr : ∀ i j, i ≠ j → ∃ x ∈ (Y : Set S.X), ¬ PeriodMatch (values f x i) (values f x j)) :
    ∃ D : Set S.X, IsClosed D ∧ ¬ (Y : Set S.X) ⊆ D ∧ ∀ Z ≤ Y,
      Moves f 0 Z → Moves f 1 Z → (∀ x ∈ (Z : Set S.X), (parameterClasses (values f x)).ncard ≤ 1) →
      (Z : Set S.X) ⊆ D := by
  obtain ⟨P,hp,h⟩ := exists_j_relation hf (Y:=Y) (by omega)
  obtain ⟨K,D,H,hK,hD,hH,hval⟩ := countable_remainder P hp
  letI := hD.to_subtype
  letI := hH.to_subtype
  let J := {u : Fin 3 × Fin 3 × H // u.1 ≠ u.2.1 ∧ 0 < u.2.2.val}
  let pair := fun u : J => {x : S.X | CM.Correspondence u.val.2.2.val (js f x u.val.1) (js f x u.val.2.1)}
  have hp' (u : J) : IsClosed (pair u) ∧ ¬ (Y : Set S.X) ⊆ pair u := by
    refine ⟨closed_pair hf u.property.2 _ _,fun ht => ?_⟩
    obtain ⟨x,hx,hn⟩ := hr _ _ u.property.1
    exact hn ((IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr
      ⟨_,u.property.2,ht hx⟩)
  let vert := fun (i : Fin 3) (c : ℂ) => {x : S.X | js f x i = c}
  let B := (⋃ u : J, pair u) ∪ ⋃ c : D, vert 2 c
  have hb : IsClosed B ∧ ¬ (Y : Set S.X) ⊆ B :=
    bounds_join (bounds_union hp') (bounds_union (fun c : D => ⟨closed_js hf c.val,h₂ c.val⟩))
  refine ⟨B,hb.1,hb.2,fun Z hZ h₀ h₁ hm => ?_⟩
  by_contra hn
  let L := insert B (vert 0 '' K ∪ vert 1 '' K)
  have hl : L.Countable := ((hK.image _).union (hK.image _)).insert B
  letI := S.M.locallyCompactSpace_points
  obtain ⟨x,hx,he⟩ := S.M.exists_avoiding_countable Z hl (by
    rintro _ (rfl | ⟨a,_,rfl⟩ | ⟨b,_,rfl⟩)
    · exact ⟨hb.1,hn⟩
    · exact ⟨closed_js hf a,h₀ a⟩
    exact ⟨closed_js hf b,h₁ b⟩)
  have ht : x ∉ B := fun hh => he ⟨B,Or.inl rfl,hh⟩
  have ha : js f x 0 ∉ K := fun hh => he ⟨_,Or.inr (Or.inl ⟨_,hh,rfl⟩),rfl⟩
  have ha' : js f x 1 ∉ K := fun hh => he ⟨_,Or.inr (Or.inr ⟨_,hh,rfl⟩),rfl⟩
  rcases hval (values f x) (fun i => coord_notMem _) (hm x hx) (h x (hZ hx)) ha ha' with hc | ⟨i,j,hij,n,hn,hp',hg⟩
  · exact ht (Or.inr (mem_iUnion.mpr ⟨⟨_,hc⟩,rfl⟩))
  exact ht (Or.inl (mem_iUnion.mpr ⟨⟨⟨i,j,n,hn⟩,hij,hp'⟩,hg⟩))

end
end ZilberPink.Legendre.TriangleCusp
