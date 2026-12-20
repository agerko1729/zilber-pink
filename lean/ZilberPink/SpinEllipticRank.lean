import ZilberPink.SpinEllipticList
import ZilberPink.SpinEllipticEnd
import ZilberPink.SpinSweepRanks
import ZilberPink.EllipticPowerTest

/-! Equality of the simultaneous orbit dimensions of split ternary structures and their elliptic lifts. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Set Function WeightedVariation
noncomputable section


open Legendre.Factors (Decomposition)
open SpinSweep (Preserves)

theorem EllipticLift.preserves {F : Frame} (D : EllipticLift F) : Preserves D.elliptic F.system := by
  refine ⟨D.representation,fun Y => le_antisymm ?_ (D.representation.orbit_le Y)⟩
  rw [← D.elliptic.V.endomorphisms_orbit Y]
  exact D.representation_end.orbit_le Y

variable {ι : Type} {F : ι → Frame} (D : ∀ i, EllipticLift (F i))

theorem ellipticSum_preserves (L : List ι) : Preserves (ellipticSum D L) (joint F L) := by
  induction L with
  | nil => exact Preserves.of_both (representation_empty _ _) (representation_empty _ _)
  | cons i L ih => exact (D i).preserves.plus ih

variable [Fintype ι] {r : ℕ} {P : ι → MTQuotient r 3} {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r}

theorem Splits.preserves_elliptic (h : Splits F P a B) (hB : Polarized 0 a Q B) :
    Preserves (ellipticSum D Finset.univ.toList) (system hB) :=
  (ellipticSum_preserves D _).trans (Preserves.of_both (h.quotient hB).representation (h.representation hB _))

theorem Splits.exists_elliptic_ranked (h : Splits F P a B) (hB : Polarized 0 a Q B) (hi : ∀ i, Isotropic (F i).Q) :
    ∃ (E : WeightedVariation base.M 1) (u : Fin (Fintype.card ι) → ℂ),
      Nonempty (Decomposition E.V.label (E.V.H Joint.mark Joint.mark) u) ∧
        E.V.LocalHodgeRepresentation (system hB).V ∧ E.V.pointOrbitRank Joint.mark = Joint.rank hB := by
  let D := fun i => Classical.choice ((F i).ellipticLift (hi i))
  let L := (Finset.univ : Finset ι).toList
  have he : L.length = Fintype.card ι := by rw [show L = Finset.univ.toList from rfl,Finset.length_toList,Finset.card_univ]
  rw [← he]
  obtain ⟨u,hu⟩ := ellipticSum_decomposition D L
  have hr := h.preserves_elliptic D hB
  exact ⟨_,u,hu,hr.represents,hr.point_eq Joint.mark⟩

theorem Splits.exists_elliptic_compressed (h : Splits F P a B) (hB : Polarized 0 a Q B)
    (hi : ∀ i, Isotropic (F i).Q) :
    ∃ (E : WeightedVariation base.M 1) (u : Fin (Joint.rank hB).toNat → ℂ),
      Nonempty (Decomposition E.V.label (E.V.H Joint.mark Joint.mark) u) ∧
        E.V.LocalHodgeRepresentation (system hB).V ∧ E.V.pointOrbitRank Joint.mark = Joint.rank hB := by
  obtain ⟨E,u,⟨M⟩,hr,he⟩ := h.exists_elliptic_ranked hB hi
  have hm : (Joint.rank hB).toNat = (Legendre.Factors.classes u).ncard := by
    rw [←he,M.pointOrbitRank E.weight,Int.toNat_natCast]
  rw [hm]
  obtain ⟨v,hv⟩ := M.exists_compression
  exact ⟨E,v,hv,hr,he⟩

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
