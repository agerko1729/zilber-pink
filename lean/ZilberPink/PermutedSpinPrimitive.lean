import ZilberPink.PermutedSpinSystem
import ZilberPink.PermutedSpinOrbit

/-!
# One rational ternary ideal suffices in the irreducible case

All simple ideals are then monodromy translates of the given
one. The irreducibility assumption concerns the monodromy
representation over the rationals, without a connectedness condition.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine Module ScottMotion PathCover Infinitesimal.Equations.Filtered
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}
variable (D : V.MonodromySplit (smooth P) z) (J K : LieIdeal ℂ (D.movingLie ℂ))

theorem coordinates_nonzero (hJ : IsAtom J) : D.idealCoordinates J ≠ ⊥ := by
  intro h
  apply hJ.ne_bot
  refine bot_unique fun u hu => ?_
  obtain ⟨v,rfl⟩ := (D.movingLieEquiv ℂ).surjective u
  have hv : v ∈ D.idealCoordinates J := hu
  rw [h,Submodule.mem_bot] at hv
  rw [hv,map_zero]
  exact LieSubmodule.zero_mem _

theorem image_atom (T : D.moving.variation.monodromyGroup z) (hJ : IsAtom J) (hK : IsAtom K)
    (ht : MapsTo T.val.l.mulVec (D.idealCoordinates J) (D.idealCoordinates K)) :
    (D.idealCoordinates J).map T.val.flatEquiv.toLinearMap = D.idealCoordinates K := by
  have hT : T.val.v ∈ D.E.bracketGroup := GroupRigidity.monodromy_preserves_bracket D z
    (mem_matrixClosure _ (T⁻¹).property)
  rcases atom_transition D K J hK hT with h|h
  · refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ht) fun v hv => ?_
    refine ⟨_,h hv,?_⟩
    change T.val.l.mulVec (T.val.v.mulVec v) = v
    rw [mulVec_mulVec,T.val.lv,one_mulVec]
  exfalso
  apply coordinates_nonzero D J hJ
  refine bot_unique fun v hv => ?_
  have hm := h (ht hv)
  rw [mulVec_mulVec,T.val.vl,one_mulVec] at hm
  rw [←(coordinates_compl D J).inf_eq_bot]
  exact ⟨hv,hm⟩

theorem orbit_atoms (hi : D.moving.variation.RationallyIrreducible (A:=ClosedFamily.plane P) z)
    (hJ : IsAtom J) (hr : Defined (D.idealCoordinates J)) (hK : IsAtom K) :
    ∃ T : D.moving.variation.monodromyGroup z,
      (D.idealCoordinates J).map T.val.flatEquiv.toLinearMap = D.idealCoordinates K := by
  by_contra! hn
  have hh : (⊤ : Submodule ℂ (Vec D.s)) ≤ D.idealCoordinates K.killingCompl := by
    rw [←orbit_span hi hr (coordinates_nonzero D J hJ)]
    refine iSup_le fun T => ?_
    have ht := GroupRigidity.monodromy_preserves_bracket D z (mem_matrixClosure _ T.property)
    rcases atom_transition D J K hJ ht with h|h
    · exact (hn T (image_atom D J K T hJ hK h)).elim
    exact Submodule.map_le_iff_le_comap.mpr h
  have ht := (coordinates_compl D K).inf_eq_bot
  rw [top_unique hh,inf_top_eq] at ht
  exact coordinates_nonzero D K hK ht

def HasTernaryIdeal : Prop := ∃ J : LieIdeal ℂ (D.movingLie ℂ),
  IsAtom J ∧ finrank ℂ (D.idealCoordinates J) = 3 ∧ Defined (D.idealCoordinates J)

theorem ternary_of_irreducible (hi : D.moving.variation.RationallyIrreducible (A:=ClosedFamily.plane P) z)
    (h : HasTernaryIdeal D) : TernaryIdeals D := by
  obtain ⟨J,hJ,hd,hr⟩ := h
  intro K hK
  obtain ⟨T,he⟩ := orbit_atoms D J K hi hJ hr hK
  rw [←he,T.val.flatEquiv.finrank_map_eq]
  exact ⟨hd,hr.map _⟩

theorem omits_primitive (hi : V.RationallyIrreducible (A:=ClosedFamily.plane P) z)
    (ht : V.EqualLoopTraces D.moving.variation) (h : HasTernaryIdeal D) (w : punctured P) : OmitsDisks V w :=
  omits_ternary D (ternary_of_irreducible D (irreducible_transfer hi ht) h) w

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
