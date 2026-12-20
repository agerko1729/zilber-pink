import ZilberPink.CodimensionTestElliptic
import ZilberPink.CodimensionTestPeriod

/-!
# Numerical drops losing at most one period dimension

The union is relative to an irreducible closed input.
An enlarged period optimum is also a source optimum.
-/

namespace ZilberPink.Legendre.HeckeDivisor

open Set Function Coordinates ModelObj Factors DisjointCusp AffineLine TriangleCusp
noncomputable section
variable {I : Type} {S : ModelObj} {f : I → S.X → Space twice} {Y Z T : Subvariety S.X}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i))

theorem NoArithmeticContraction.mono (h : NoArithmeticContraction hf Y Z) (hle : Z ≤ T) :
    NoArithmeticContraction hf Y T := by
  intro e ha hd ht
  have hu : image hf e Z ≤ image hf e T := closure_mono (image_mono hle)
  have hz := (sdim_strictMono (power 3).smooth.1).monotone hu
  have hn : 0 ≤ sdim (image hf e Z) := Int.natCast_nonneg _
  exact h e ha hd (by omega)

theorem Retains.mono (h : Retains f Y Z) (hle : Z ≤ T) : Retains f Y T := by
  intro i hi
  obtain ⟨x,hx,y,hy,hn⟩ := h i hi
  exact ⟨x,hle hx,y,hle hy,hn⟩

variable {W : WeightedVariation S.M 1} {Q : Subvariety S.X → Prop}

theorem periodUnion_of_finite (hQ : ∀ Z T, Z ≤ T → Q Z → Q T)
    (h : {Z ∈ drops W Y | Q Z}.Finite) :
    FiniteUnion {Z ∈ CodimensionTest.periodDrops W.V 1 Y | Q Z} := by
  apply (finiteUnion_iff_maximal S.smooth.1).mpr
  refine h.subset fun Z hz => ?_
  have hs := CodimensionTest.periodMembers_subset W.V 1 Y (CodimensionTest.maximal_periodDrops hQ hz)
  rw [CodimensionTest.members_one] at hs
  have hn : Z ≠ Y := fun he => hz.1.1.2.2.ne (congrArg W.V.data.δ he)
  exact ⟨hs.resolve_left hn,hz.1.2⟩

variable [Finite I] (P : Parameters W (values f))

include P in
theorem periodUnion_without_contraction (Y : Subvariety S.X) :
    FiniteUnion {Z ∈ CodimensionTest.periodDrops W.V 1 Y | NoArithmeticContraction hf Y Z} :=
  periodUnion_of_finite (fun _ _ hl h => h.mono hf hl) (finite_without_contraction hf P Y)

include P hf in
theorem periodUnion_retaining (Y : Subvariety S.X) :
    FiniteUnion {Z ∈ CodimensionTest.periodDrops W.V 1 Y | Retains f Y Z} :=
  periodUnion_of_finite (fun _ _ hl h => h.mono hl) (finite_retaining hf P Y)

include P in
theorem periodUnion_of_nonarithmetic_triples (h : NonarithmeticTriples hf Y) :
    FiniteUnion (CodimensionTest.periodDrops W.V 1 Y) := by
  have he : {Z ∈ CodimensionTest.periodDrops W.V 1 Y | NoArithmeticContraction hf Y Z} =
      CodimensionTest.periodDrops W.V 1 Y :=
    subset_antisymm (fun _ hz => hz.1) (fun _ hz => ⟨hz,fun e ha hd _ => h e ha hd⟩)
  rw [←he]
  exact periodUnion_without_contraction hf P Y

theorem pointPeriodUnion_iff_arithmetic :
    (∀ (A : ModelObj) (V : WeightedVariation A.M 1), PointDecomposable V →
      ∀ Y, FiniteUnion (CodimensionTest.periodDrops V.V 1 Y)) ↔ ArithmeticTriples ∧ ArithmeticPairs := by
  rw [←pointEllipticCodimension_one_iff]
  refine ⟨fun h A V hm => CodimensionTest.inputs_iff_finite.mp
    (CodimensionTest.inputs_iff_periodUnion.mpr (h A V hm)),?_⟩
  exact fun h A V hm => (h A V hm).period.union

end
end ZilberPink.Legendre.HeckeDivisor
