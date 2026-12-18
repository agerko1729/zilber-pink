import ZilberPink.CompactOrbits
import ZilberPink.SmoothSpecial
import ZilberPink.UniformDetector

/-!
# Finiteness from detector pairings in fixed tensor representations

Choose a finite set of tensor exponents before specifying the
base or the variation. The choice needs only the rank and a
bound on the torus characters. On a smooth base, the bounded
class property in these representations suffices to turn a
bound on detector self-pairings into finiteness.
-/

namespace ZilberPink.Coordinates

open Set Tensor Twist

namespace Tensor

private theorem exists_detector_formats (r b : ℕ) :
    ∃ F : Finset (ℕ × ℕ), ∀ (w : ℤ) (a : Fin r → ℤ), MatrixWords.characterDegree w a ≤ b →
      ∀ B : Mat r, B.det ≠ 0 → ∃ D : LineDetector (pointGroup w a B), (D.m, D.k) ∈ F := by
  obtain ⟨m, k, h⟩ := uniform_pointGroup_detector r b
  refine ⟨(Finset.range (k + 1)).image (fun j => (m, j)), fun w a ha B hB => ?_⟩
  obtain ⟨D, hm, hk⟩ := h w a ha B hB
  exact ⟨D, Finset.mem_image.mpr ⟨D.k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), by rw [hm]⟩⟩

/-- Fixed before choosing the frame, the variation, or any test subset. -/
noncomputable def detectorFormats (r b : ℕ) : Finset (ℕ × ℕ) := (exists_detector_formats r b).choose

theorem exists_detector_in_formats {r b : ℕ} (w : ℤ) (a : Fin r → ℤ) (ha : MatrixWords.characterDegree w a ≤ b)
    {B : Mat r} (hB : B.det ≠ 0) :
    ∃ D : LineDetector (pointGroup w a B), (D.m, D.k) ∈ detectorFormats r b :=
  (exists_detector_formats r b).choose_spec w a ha B hB

end Tensor

namespace Variation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

noncomputable def detectorFormats : Finset (ℕ × ℕ) :=
  Tensor.detectorFormats r (MatrixWords.characterDegree V.weight V.label)

/-- Only the weight-zero variations in the prescribed list are tested. -/
def DetectorComponents : Prop :=
  ∀ t ∈ V.detectorFormats, (V.tensorVariation t.1 t.2).HasBoundedComponents

/-- Bounded components in the prescribed list also imply algebraicity
of every transported point-group locus. -/
theorem closedTransported_of_detectorComponents (hc : V.DetectorComponents) : V.ClosedTransported := by
  intro i x hi
  obtain ⟨D, hD⟩ := exists_detector_in_formats V.weight V.label le_rfl (V.polarized i x hi).basis
  obtain ⟨K, hK⟩ := exists_nat_ge (pairing (liftRep D.m D.k V.weight (V.Q i))
    (proj D.m D.k V.weight D.v) (proj D.m D.k V.weight D.v)).re
  apply V.isClosed_of_boundedOrbits (hc (D.m, D.k) hD) (K := K)
  exact ⟨i, D.v, D.integral, supported_of_balanced (V.polarized i x hi).basis
    (V.balanced_detector hi D), hK, V.transported_eq_orbitLocus hi D⟩

open scoped ComplexOrder in
theorem detector_pair_pos {i x : X} (hi : x ∈ V.patch i) (D : LineDetector (V.markedGroup i x)) :
    0 < (pair D.m D.k (V.Q i) D.v D.v).re :=
  (Complex.pos_iff.mp (pair_pos (V.polarized i x hi) D.integral D.ne (V.balanced_detector hi D))).1

variable [IrreducibleSpace X]

/-- An integral detector of a generic group, taken in any local
marking, with the indicated bound on its tensor self-pairing. -/
def detectorsBelow (H : ℝ) : Set (Subvariety X) :=
  {Z | ∃ x ∈ (Z : Set X), V.dimPointLie x = V.data.g Z ∧
    ∃ i, x ∈ V.patch i ∧ ∃ D : LineDetector (V.markedGroup i x),
      (D.m, D.k) ∈ V.detectorFormats ∧ (pair D.m D.k (V.Q i) D.v D.v).re ≤ H}

def BoundedPairings (U : Set (Subvariety X)) : Prop :=
  ∃ H : ℝ, U ⊆ V.detectorsBelow H

theorem detectorsBelow_mono : Monotone V.detectorsBelow :=
  fun _ _ h _ ⟨x, hx, hg, i, hi, D, hf, hd⟩ => ⟨x, hx, hg, i, hi, D, hf, hd.trans h⟩

theorem exists_detectorsBelow (Z : Subvariety X) : ∃ H, Z ∈ V.detectorsBelow H := by
  obtain ⟨x, hx, hg⟩ := (V.group_isGreatest Z).1
  obtain ⟨D, hD⟩ := exists_detector_in_formats V.weight V.label le_rfl (V.polarized _ _ (V.covers x)).basis
  exact ⟨_, x, hx, hg, x, V.covers x, D, hD, le_rfl⟩

theorem boundedPairings_of_finite {U : Set (Subvariety X)} (h : U.Finite) : V.BoundedPairings U := by
  choose b hb using V.exists_detectorsBelow
  obtain ⟨H, hH⟩ := (h.image b).bddAbove
  exact ⟨H, fun Z hZ => V.detectorsBelow_mono (hH (mem_image_of_mem b hZ)) (hb Z)⟩

theorem finite_special_detectorsBelow (hs : M.Smooth) (hc : V.DetectorComponents) (H : ℝ) :
    (V.data.special ∩ V.detectorsBelow H).Finite := by
  letI := M.noetherian
  obtain ⟨K, hK⟩ := exists_nat_ge H
  let W := ⋃ t ∈ V.detectorFormats, V.boundedOrbits t.1 t.2 K
  have hW : W.Finite := V.detectorFormats.finite_toSet.biUnion fun t ht => V.finite_boundedOrbits (hc t ht) K
  have hw : ∀ S ∈ W, IsClosed S := by
    intro S hS
    obtain ⟨t, ht, hm⟩ := mem_iUnion₂.mp hS
    exact V.isClosed_of_boundedOrbits (hc t ht) hm
  have hf : (⋃ S ∈ W, maximalMembers (inside S)).Finite :=
    hW.biUnion fun S hS => finite_maximalMembers_inside (hw S hS)
  apply hf.subset
  rintro Z ⟨hz, x, hx, hg, i, hi, D, ht, hd⟩
  let S := V.transported i (V.markedGroup i x)
  have hp := supported_of_balanced (V.polarized _ _ hi).basis (V.balanced_detector hi D)
  have hS : S ∈ V.boundedOrbits D.m D.k K := by
    refine ⟨i, D.v, D.integral, hp, ?_, V.transported_eq_orbitLocus hi D⟩
    rw [pairing_proj (V.Q i) hp]
    exact hd.trans hK
  exact mem_iUnion₂.mpr ⟨S, mem_iUnion₂.mpr ⟨(D.m, D.k), ht, hS⟩,
    (V.special_iff_maximal_transported_smooth hs hx hi hg).mp hz⟩

/-- In the given formats, a family of special subvarieties is
finite exactly when its detecting self-pairings can be bounded. -/
theorem finite_iff_boundedPairings (hs : M.Smooth) (hc : V.DetectorComponents)
    {U : Set (Subvariety X)} (hu : U ⊆ V.data.special) : U.Finite ↔ V.BoundedPairings U := by
  refine ⟨V.boundedPairings_of_finite, ?_⟩
  rintro ⟨H, hH⟩
  exact (V.finite_special_detectorsBelow hs hc H).subset (subset_inter hu hH)

/-- Take maximal members of the two families separately. -/
def testMaxima (A : Set X) : Set (Subvariety X) :=
  maximalMembers V.data.numerical ∪ maximalMembers (V.data.atypical (inside A))

/-- No condition on the subset used as the second test is required. -/
theorem conclusion_iff_boundedPairings (hs : M.Smooth) (hc : V.DetectorComponents) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedPairings (V.testMaxima A) := by
  have hu : V.testMaxima A ⊆ V.data.special := by
    rintro Z (h | h)
    · exact h.1.1
    · exact h.1.elim And.left And.left
  rw [← V.finite_iff_boundedPairings hs hc hu]
  refine ⟨fun h => h.1.1.union h.2.1, fun h => ?_⟩
  exact ⟨finiteLocus_of_finite_max hs.1 _ (h.subset subset_union_left),
    finiteLocus_of_finite_max hs.1 _ (h.subset subset_union_right)⟩

end Variation
end ZilberPink.Coordinates
