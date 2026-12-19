import ZilberPink.DetectorLength
import ZilberPink.AATHeight
import ZilberPink.CompactOrbits
import ZilberPink.TensorComplexity

/-!
# Bounding the format and polarization of a detector by intrinsic height
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open Tensor Twist

variable (V) {Z Y : Subvariety X}

/-- The constant uses only the rank and Hodge indices. -/
theorem intrinsic_detector :
    ∃ C : ℕ, ∀ (Z : Subvariety X) (H : ℕ), V.intrinsicHeight Z ≤ H →
      Z ∈ V.smallDetector (C * H^2) := by
  let t := basisFormats r (MatrixWords.characterDegree V.weight V.label)
  let c := fun j => Fintype.card (Word r t.1 j)
  let C := max (max t.1 (3*t.2)) ((Finset.range (t.2+1)).sup c)
  refine ⟨C,fun Z H hH => ?_⟩
  obtain ⟨x,hx,hg,hb⟩ := V.intrinsicHeight_spec Z
  have hi := V.covers x
  have hB := V.polarized x x hi
  obtain ⟨D,hm,hk⟩ := exists_detector_in_basisFormats (w := V.weight) (a := V.label) hB.basis
  change D.m = t.1 at hm
  change D.k ≤ t.2 at hk
  obtain ⟨d,hm',hk',hd⟩ := D.of_pairBound hB (H := H)
    (fun p => by rw [hm]; exact (hb.2 D.k hk p).mono hH)
  have hle : C ≤ C * H^2 := le_mul_of_one_le_right' (one_le_pow₀ (by have := hb.1; omega))
  have hmC : t.1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hkC : 3*t.2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hc : Fintype.card (Word r D.m D.k) ≤ C := by
    rw [hm]
    exact (Finset.le_sup (f := c) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  refine ⟨x,hx,hg,x,hi,d,by omega,by omega,?_⟩
  rw [pairing_proj _ (supported_of_balanced hB.basis (V.balanced_detector hi d)),Nat.cast_mul,Nat.cast_pow]
  exact hd.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _))

theorem intrinsicHeight_eq_of_group (hs : M.Smooth) (hle : Z ≤ Y) (hg : V.data.g Z = V.data.g Y) :
    V.intrinsicHeight Z = V.intrinsicHeight Y := by
  obtain ⟨x,hx,hm⟩ := (V.group_isGreatest Z).1
  have he (H) := (V.intrinsicBound_iff hs hx hm H).trans
    (V.intrinsicBound_iff hs (hle hx) (hm.trans hg) H).symm
  exact le_antisymm (V.intrinsicHeight_le _ ((he _).mpr (V.intrinsicHeight_spec Y)))
    (V.intrinsicHeight_le _ ((he _).mp (V.intrinsicHeight_spec Z)))

end
end ZilberPink.Coordinates.Variation
