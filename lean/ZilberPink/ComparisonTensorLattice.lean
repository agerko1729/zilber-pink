import ZilberPink.ComparisonTensorHeight
import ZilberPink.ComparisonLatticePowers
import ZilberPink.RemarkingData

/-!
# Intrinsic estimates are independent of a change of polarization

Allow any polarization of the transported system that meets
the reference-lattice conditions. The intrinsic heights before
and after the change differ by at most uniform linear factors.
-/

namespace ZilberPink.Coordinates.Variation.ReferenceLattice

open IntegralImages
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} (D : V.ReferenceLattice z) (hs : M.Smooth)

theorem localQuotients : V.LocalHodgeQuotient (D.variation hs) ∧ (D.variation hs).LocalHodgeQuotient V := by
  have ht (x : X) := (D.marking x).torusMatch_mul V.weight V.label (V.polarized x x (V.covers x)).basis
  constructor
  · apply LocalHodgeQuotient.of_pointwise (V:=V) (W:=D.variation hs) hs rfl
    exact fun x => ⟨MTQuotient.ofChange (D.marking x),ht x⟩
  apply LocalHodgeQuotient.of_pointwise (V:=D.variation hs) (W:=V) hs rfl
  exact fun x => ⟨MTQuotient.ofChange (D.marking x)⁻¹,(ht x).inv⟩

theorem intrinsic_comparable :
    ∃ d : ℕ, ∀ Z : Subvariety X, (D.variation hs).intrinsicHeight Z ≤ d*V.intrinsicHeight Z ∧
      V.intrinsicHeight Z ≤ d*(D.variation hs).intrinsicHeight Z := by
  obtain ⟨d,hd⟩ := (D.localQuotients hs).1.intrinsic_of_same_format hs rfl
  obtain ⟨e,he⟩ := (D.localQuotients hs).2.intrinsic_of_same_format hs rfl
  exact ⟨max d e,fun Z => ⟨(hd Z).trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
    (he Z).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩⟩

theorem optimalHeightBound_iff (A : Set X) :
    V.OptimalHeightBound A ↔ (D.variation hs).OptimalHeightBound A := by
  obtain ⟨d,hd⟩ := D.intrinsic_comparable hs
  unfold OptimalHeightBound
  rw [D.data_eq hs]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨d+k,fun Z hZ => ((hd Z).1.trans (Nat.mul_le_mul_left d (hk Z hZ))).trans (mul_pow_le (by omega) d k)⟩
  rintro ⟨k,hk⟩
  exact ⟨d+k,fun Z hZ => ((hd Z).2.trans (Nat.mul_le_mul_left d (hk Z hZ))).trans (mul_pow_le (by omega) d k)⟩

end
end ZilberPink.Coordinates.Variation.ReferenceLattice
