import ZilberPink.ABDDiagonal
import ZilberPink.AAWLocal
import ZilberPink.AAWFiniteness
import ZilberPink.ProjectiveClasses
import ZilberPink.CompactBasisCriterion

/-!
# Ordinary descent and finiteness from varying displacement

The extra constant-sequence comparison in a whole neighborhood
is unnecessary. The intrinsic height estimate remains a separate
hypothesis.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {A : Set X} (hp : V.HasDisplacedPatches A)

include hp

theorem HasDisplacedPatches.mono {B : Set X} (h : B ⊆ A) : V.HasDisplacedPatches B := fun x hx => hp x (h hx)

theorem HasDisplacedPatches.sequential {x : X} (hx : x ∈ A) :
    ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L), D.SequentialDisplacement := by
  obtain ⟨d,L,D,hD⟩ := hp x hx
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨d,L,D,I,hi,fun y hy u hu => ?_⟩
  obtain ⟨g,hg,hg'⟩ := hD I u hi hu 0
  exact ⟨g,hg.le,hg' y hy⟩

theorem HasDisplacedPatches.ordinary (hM : M.StableOverAlgebraics) {Z : Subvariety X}
    (hz : (Z : Set X) ⊆ A) (ht : V.ClosedTensorOrbits ∨ sdim (hM.envelope Z) ≤ 1) :
    ∃ q : V.MarkedGraph (hM.envelope Z), q.OrdinaryInput Z := by
  apply ordinary_of_patches hM Z ht isClosed_empty
    (fun he => Z.isIrreducible.1.ne_empty (Set.subset_empty_iff.mp he))
  intro x hx _
  obtain ⟨d,L,D,hD⟩ := hp.sequential (hz hx)
  exact ⟨d,L,D,D.hasRepresentatives_of_sequential hM Z hD⟩

variable (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hk : M.ClassicallyCompact)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
include hs hM hk hA

theorem HasDisplacedPatches.descent {Z : Subvariety X} (hz : Z ∈ optima V.data.e (inside A)) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  obtain ⟨q,hq⟩ := hp.ordinary hM hz.1 (Or.inl (V.closedTensorOrbits_of_projective hs.2 hk.projective))
  obtain ⟨P⟩ := q.ordinary hs.2 hM hq
  exact V.optimum_defined_of_germ hM hs.1 hA hz P

theorem HasDisplacedPatches.inputs (hh : V.HasIntrinsicEstimate A) : V.CompactComparisonInputs A :=
  V.compactComparisonInputs_of_subpower (fun _ hz => hp.descent hs hM hk hA hz) hp
    (fun I u Z hI hu hz => hh I u Z hI hu (fun i => ⟨(hz i).1,hp.descent hs hM hk hA (hz i)⟩))

theorem HasDisplacedPatches.finite (hh : V.HasIntrinsicEstimate A) :
    (optima V.data.e (inside A)).Finite :=
  (hp.inputs hs hM hk hA hh).finite_of_compact hs hM hA hk

theorem HasDisplacedPatches.finite_iff_polynomial :
    (optima V.data.e (inside A)).Finite ↔ ∃ (C : ℝ) (N : ℕ),
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
        (V.intrinsicHeight Z : ℝ) ≤ C * (1 + (M.chartCost Z : ℝ))^N := by
  constructor
  · intro hf
    obtain ⟨C,hC⟩ := (hf.image V.intrinsicHeight).bddAbove
    refine ⟨C,0,fun Z hz _ => ?_⟩
    rw [pow_zero,mul_one,Nat.cast_le]
    exact hC (Set.mem_image_of_mem _ hz)
  rintro ⟨C,N,hh⟩
  have hd (Z) (hz : Z ∈ optima V.data.e (inside A)) := hp.descent hs hM hk hA hz
  exact (V.compactComparisonInputs_of_polynomial hd hp
    (fun Z hz => hh Z hz (hd Z hz))).finite_of_compact hs hM hA hk

end ZilberPink.Coordinates.Variation
