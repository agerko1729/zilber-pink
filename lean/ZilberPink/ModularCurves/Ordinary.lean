import ZilberPink.QuadraticSum.Height
import ZilberPink.ModularCurves.Matches

/-!
# Residual Hecke matches on modular curves

On an arithmetic curve a CM value of any moving coordinate
has controlled height. Among points of orbit loss at least
two this gives a finite exceptional set. Elsewhere in a full
triple the non-CM coordinates belong to a single class.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
noncomputable section
variable {k : ℕ} {Y : Subvariety (power k).X}

theorem finite_singular_below (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    {i : Fin k} (hi : ¬ConstantSlot Y i) :
    {x ∈ DisjointCusp.below (TriangleCusp.joint k).V Y | invariant x i ∈ Andre.singular}.Finite := by
  obtain ⟨C,_,hb⟩ := CM.singular_height_subpower 1 zero_lt_one
  apply (finite_invariant_below hd ha hi C 1).subset
  rintro x ⟨hx,hy⟩
  exact ⟨hx,by simpa only [polyHeight,Real.rpow_one,pow_one] using hb _ hy⟩

private theorem one_class {u : Vec k} {i j : Fin k} (h : (parameterClasses u).ncard ≤ 1)
    (hi : u i ∉ exceptional) (hj : u j ∉ exceptional) : PeriodMatch (u i) (u j) := by
  let f := fun i => {j | PeriodMatch (u i) (u j)}
  have he : f i = f j := (ncard_le_one (toFinite _)).mp h _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  exact (same_class_iff (periods u) i j).mp he

/-- Ordinary triples in a single Hecke orbit. -/
def ordinaryTriples (Y : Subvariety (power 3).X) :=
  {x ∈ (Y : Set (power 3).X) | (∀ i, invariant x i ∉ Andre.singular) ∧
    ∀ i j, relatedJ (invariant x i) (invariant x j)}

/-- Two disjoint Hecke matches with no CM coordinate. -/
def ordinaryPairs (Y : Subvariety (power 4).X) :=
  {x ∈ coincidences Y | ∀ i, invariant x i ∉ Andre.singular}

private theorem cm_exceptions (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X)) (hm : AllMoving Y) :
    {x ∈ DisjointCusp.below (TriangleCusp.joint k).V Y | ∃ i, invariant x i ∈ Andre.singular}.Finite :=
  (finite_iUnion fun i => finite_singular_below hd ha (hm i)).subset
    (by rintro x ⟨hx,i,hi⟩;exact mem_iUnion.mpr ⟨i,hx,hi⟩)

theorem ordinaryTriples_subset {Y : Subvariety (power 3).X}
    (hd : sdim Y ≤ 1) (hr : (TriangleCusp.joint 3).V.data.a Y = 3) :
    ordinaryTriples Y ⊆ DisjointCusp.below (TriangleCusp.joint 3).V Y := by
  rintro x ⟨hx,_,he⟩
  let u := values (origin.slot line 3) x
  have hu : (parameterClasses u).ncard ≤ 1 := by
    apply (ncard_le_one (toFinite _)).mpr
    rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
    exact (same_class_iff (periods u) i j).mpr ((matched_iff x i j).mpr (he i j))
  refine ⟨hx,?_⟩
  rw [Variation.source_defect_sdim,hr,rank_ordinary]
  change ((parameterClasses u).ncard:ℤ) < 3-sdim Y
  omega

theorem ordinary_triples_iff {Y : Subvariety (power 3).X}
    (hd : sdim Y = 1) (ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X))
    (hr : (TriangleCusp.joint 3).V.data.a Y = 3) (hm : AllMoving Y) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite ↔
      (ordinaryTriples Y).Finite := by
  rw [curve_iff _ Y hd.le]
  refine ⟨fun h => h.subset (ordinaryTriples_subset hd.le hr),fun h => ?_⟩
  apply ((cm_exceptions hd.le ha hm).union h).subset
  intro x hx
  let u := values (origin.slot line 3) x
  by_cases he : ∃ l, invariant x l ∈ Andre.singular
  · exact Or.inl ⟨hx,he⟩
  push Not at he
  have ho (i) : u i ∉ exceptional := fun hi => he i (Andre.singular_eq.symm ▸ mem_image_of_mem jInvariant hi)
  have hu := hx.2
  rw [Variation.source_defect_sdim,hr,hd,rank_ordinary] at hu
  change ((parameterClasses u).ncard:ℤ) < 3-1 at hu
  exact Or.inr ⟨hx.1,he,fun i j => (matched_iff x i j).mp (one_class (u:=u) (by omega) (ho i) (ho j))⟩

theorem ordinary_pairs_iff {Y : Subvariety (power 4).X}
    (hd : sdim Y ≤ 1) (ha : Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X))
    (hr : (TriangleCusp.joint 4).V.data.a Y = 4) (hm : AllMoving Y) :
    (coincidences Y).Finite ↔ (ordinaryPairs Y).Finite := by
  refine ⟨fun h => h.subset fun _ hh => hh.1,fun h => ?_⟩
  apply ((cm_exceptions hd ha hm).union h).subset
  intro x hx
  by_cases he : ∃ l, invariant x l ∈ Andre.singular
  · refine Or.inl ⟨⟨hx.1,?_⟩,he⟩
    rw [Variation.source_defect_sdim,hr,rank_ordinary]
    have hh := hx.2.rank
    omega
  exact Or.inr ⟨hx,fun l hl => he ⟨l,hl⟩⟩

def OrdinaryTest {k : ℕ} (T : Subvariety (power k).X → Set (power k).X) : Prop :=
  ∀ Y, sdim Y = 1 → (TriangleCusp.joint k).V.data.a Y = k →
    Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X) →
    AllMoving Y → (T Y).Finite

/-- This is a reduction. The two tests themselves remain. -/
theorem curveFiniteness_iff_ordinary :
    CurveFiniteness ↔ OrdinaryTest ordinaryTriples ∧ OrdinaryTest ordinaryPairs := by
  rw [FixedSlots.moving_iff]
  have h₃ : MovingTriples ↔ OrdinaryTest ordinaryTriples := by
    constructor
    · intro h Y hd hr ha hm
      exact (ordinary_triples_iff hd ha hr hm).mp
        ((ordinary_finite_iff_arithmeticPoints 3 Y hr.le).mpr (h Y hd hr ha hm))
    intro h Y hd hr ha hm
    exact (ordinary_finite_iff_arithmeticPoints 3 Y hr.le).mp
      ((ordinary_triples_iff hd ha hr hm).mpr (h Y hd hr ha hm))
  have h₄ : MovingPairs ↔ OrdinaryTest ordinaryPairs := by
    constructor
    · intro h Y hd hr ha hm
      exact (ordinary_pairs_iff hd.le ha hr hm).mp
        ((finite_pairs_iff_algebraic hd.le hr).mpr (h Y hd hr ha hm))
    intro h Y hd hr ha hm
    exact (finite_pairs_iff_algebraic hd.le hr).mp
      ((ordinary_pairs_iff hd.le ha hr hm).mpr (h Y hd hr ha hm))
  exact and_congr h₃ h₄

theorem finite_triple_of_one_test {Y : Subvariety (power 3).X}
    (hd : sdim Y ≤ 1) (ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X))
    (hr : (TriangleCusp.joint 3).V.data.a Y = 3) (hm : AllMoving Y)
    {i j : Fin 3} (hij : i ≠ j) (ht : PairTest Y i j) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  by_cases hd' : sdim Y = 1
  swap
  · exact finite_of_dim_lt_one _ (by omega)
  apply (ordinary_triples_iff hd' ha hr hm).mpr
  exact (ht.finite hd ha hr hm hij).subset fun x hx => ⟨ordinaryTriples_subset hd hr hx,hx.2.2 i j⟩

end
end ZilberPink.Legendre.ModularValuation
