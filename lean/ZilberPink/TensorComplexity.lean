import ZilberPink.BoundedOrbits
import ZilberPink.SpecialComponent
import ZilberPink.Conjecture

/-!
# A concrete size criterion using the original tensor lattices

The bound here controls two tensor exponents and the self-pairing.
It concerns a detector for a generic point group, in any marking.
Existence of individual detectors is proved without a uniform bound.
No statement here supplies that bound for the maximal atypical loci.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor Twist

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
variable {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- The coordinates and the bilinear form come from the original
variation. There is no free coordinate encoding or free cost. -/
def smallDetector (N : ℕ) : Set (Subvariety X) :=
  {Z | ∃ x ∈ (Z : Set X), V.dimPointLie x = V.data.g Z ∧
    ∃ i, x ∈ V.patch i ∧ ∃ b : LineDetector (V.markedGroup i x),
      b.m ≤ N ∧ b.k ≤ N ∧
      (pairing (liftRep b.m b.k V.weight (V.Q i))
        (proj b.m b.k V.weight b.v) (proj b.m b.k V.weight b.v)).re ≤ (N : ℝ)}

theorem smallDetector_mono : Monotone V.smallDetector := by
  rintro a b h Z ⟨x, hx, hg, i, hi, B, hm, hk, hN⟩
  exact ⟨x, hx, hg, i, hi, B, hm.trans h, hk.trans h, hN.trans (Nat.cast_le.mpr h)⟩

theorem exists_smallDetector (Z : Subvariety X) : ∃ N, Z ∈ V.smallDetector N := by
  obtain ⟨x, hx, hg⟩ := (V.group_isGreatest Z).1
  obtain ⟨b⟩ := exists_lineDetector (V.markedGroup_rational (V.covers x))
  obtain ⟨N, hN⟩ := exists_nat_ge (pairing (liftRep b.m b.k V.weight (V.Q x))
    (proj b.m b.k V.weight b.v) (proj b.m b.k V.weight b.v)).re
  exact ⟨max (max b.m b.k) N, x, hx, hg, x, V.covers x, b,
    (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    hN.trans (Nat.cast_le.mpr (le_max_right _ _))⟩

theorem bounded_of_finite {U : Set (Subvariety X)} (h : U.Finite) :
    ∃ N, U ⊆ V.smallDetector N := by
  choose cost hc using V.exists_smallDetector
  obtain ⟨N, hN⟩ := (h.image cost).bddAbove
  exact ⟨N, fun Z hZ => V.smallDetector_mono (hN (mem_image_of_mem cost hZ)) (hc Z)⟩

/-- Finiteness for each fixed detector bound. -/
theorem finite_small_special (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hg : V.ClosedTransported) (N : ℕ)
    (hf : ∀ m ≤ N, ∀ k ≤ N, (V.boundedOrbits m k N).Finite) :
    (V.data.special ∩ V.smallDetector N).Finite := by
  letI := M.noetherian
  let W := ⋃ m ∈ Iic N, ⋃ k ∈ Iic N, V.boundedOrbits m k N
  have hw : W.Finite := (finite_Iic N).biUnion (fun m hm =>
    (finite_Iic N).biUnion (fun k hk => hf m hm k hk))
  let D := {S ∈ W | IsClosed S}
  have he : (⋃ S ∈ D, maximalMembers (inside S)).Finite :=
    (hw.subset (show D ⊆ W from fun _ h => h.1)).biUnion
      (fun _ hS => finite_maximalMembers_inside hS.2)
  apply he.subset
  rintro Z ⟨hz, x, hx, hmax, i, hi, b, hm, hk, hK⟩
  let S := V.transported i (V.markedGroup i x)
  have hS : S ∈ V.boundedOrbits b.m b.k N :=
    ⟨i, b.v, b.integral, supported_of_balanced (V.polarized _ _ hi).basis
      (V.balanced_detector hi b), hK, V.transported_eq_orbitLocus hi b⟩
  have hD : S ∈ D :=
    ⟨mem_iUnion₂.mpr ⟨b.m, hm, mem_iUnion₂.mpr ⟨b.k, hk, hS⟩⟩, hg _ _ hi⟩
  exact mem_iUnion₂.mpr ⟨S, hD, (V.special_iff_maximal_transported hc hx hi hmax).mp hz⟩

/-- One bound suffices for the two sets of maximal members. -/
def BoundedMaxima (A : Set X) : Prop :=
  ∃ N, maximalMembers V.data.numerical ∪ maximalMembers (V.data.atypical (inside A)) ⊆
    V.smallDetector N

theorem conclusion_iff_boundedMaxima (hs : M.Smooth)
    (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X)) (hg : V.ClosedTransported)
    (hf : ∀ m k N, (V.boundedOrbits m k N).Finite) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedMaxima A := by
  constructor
  · exact fun h => V.bounded_of_finite (h.1.1.union h.2.1)
  · rintro ⟨N, hN⟩
    have hb := V.finite_small_special hc hg N (fun m _ k _ => hf m k N)
    constructor
    · apply finiteLocus_of_finite_max hs.1
      exact hb.subset fun _ h => ⟨h.1.1, hN (Or.inl h)⟩
    · apply finiteLocus_of_finite_max hs.1
      exact hb.subset fun _ h => ⟨h.1.elim And.left And.left, hN (Or.inr h)⟩

/-- With the bounded class theorem, a uniform detector bound is
equivalent to the desired finiteness. No arithmetic realization or
branch data enter this equivalence. The bound itself is unproved. -/
theorem conclusion_iff_of_boundedComponents (hs : M.Smooth)
    (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (h : ∀ m k, (V.tensorVariation m k).HasBoundedComponents) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedMaxima A :=
  V.conclusion_iff_boundedMaxima hs hc
    (V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_boundedComponents h))
    (fun m k N => V.finite_boundedOrbits (h m k) N) A

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates

/-- The size bound may depend on the base, the variation and the
closed input. No single global numerical bound is postulated. -/
def MaximalDetectorBound : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n), M.Smooth → ∀ (r : ℕ) (V : Variation M r)
    (A : Set X), IsClosed A → V.BoundedMaxima A

theorem maximalDetectorBound_of_strongFiniteness (h : StrongFiniteness) :
    MaximalDetectorBound := by
  intro X _ _ n M hs r V A hA
  obtain ⟨hu, hv⟩ := h X n M hs r V A hA
  exact V.bounded_of_finite (hu.1.union hv.1)

/-- This equivalence isolates a uniformity problem. It does not
establish a bound. The two geometric premises must also be proved. -/
theorem strongFiniteness_iff_maximalDetectorBound
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
      (M : ProjectiveModel X n), M.Smooth →
      (∀ Y : Subvariety X, AnalyticCover M (Y : Set X)) ∧
        (∀ r (V : Variation M r), V.weight = 0 → V.HasBoundedComponents)) :
    StrongFiniteness ↔ MaximalDetectorBound := by
  refine ⟨maximalDetectorBound_of_strongFiniteness, ?_⟩
  intro hb X _ _ n M hs r V A hA
  obtain ⟨hc, hg⟩ := h X n M hs
  exact (V.conclusion_iff_of_boundedComponents hs hc
    (fun m k => hg _ (V.tensorVariation m k) rfl) A).mpr (hb X n M hs r V A hA)

end ZilberPink.Coordinates
