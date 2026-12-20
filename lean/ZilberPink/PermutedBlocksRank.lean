import ZilberPink.PermutedIdealInvariant
import ZilberPink.FrickeIdealSimple

/-!
# The two simple ideals of a six-dimensional moving Lie algebra
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

theorem coordinates_compl :
    IsCompl (D.idealCoordinates J) (D.idealCoordinates J.killingCompl) := by
  haveI := D.isKilling_movingLie ℂ
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff.mpr (ideal_sup_complement D J)⟩
  intro v hv
  have hh : D.movingLieEquiv ℂ v ∈ J ⊓ J.killingCompl := hv
  rw [J.isCompl_killingCompl.inf_eq_bot,LieSubmodule.mem_bot] at hh
  exact (Submodule.mem_bot ℂ).mpr ((D.movingLieEquiv ℂ).injective (hh.trans (map_zero _).symm))

theorem coordinates_dim : finrank ℂ (D.idealCoordinates J) = finrank ℂ J := by
  rw [Variation.MonodromySplit.idealCoordinates,Submodule.comap_equiv_eq_map_symm]
  exact (D.movingLieEquiv ℂ).symm.finrank_map_eq _

open LieAlgebra LieAlgebra.IsKilling in
theorem atom_three (hs : D.s ≤ 7) (hJ : IsAtom J) :
    finrank ℂ (D.idealCoordinates J) = 3 := by
  letI := D.isSemisimple_movingLie ℂ
  letI := LieAlgebra.IsSemisimple.isSimple_of_isAtom J hJ
  have hd := (D.idealCoordinates J).finrank_le
  rw [finrank_pi,Fintype.card_fin,coordinates_dim] at hd
  rw [coordinates_dim]
  have hu := FrickeIdeal.simple_dimension J (hd.trans hs)
  have hn : finrank ℂ J ≠ 0 := by
    intro h
    have hb := Submodule.finrank_eq_zero.mp (show finrank ℂ J.toSubmodule = 0 from h)
    exact hJ.ne_bot (LieSubmodule.toSubmodule_injective hb)
  obtain ⟨x,hx⟩ := exists_isCartanSubalgebra_engel ℂ J
  let H := LieSubalgebra.engel ℂ x
  letI : H.IsCartanSubalgebra := hx
  let R := rootSystem H
  obtain ⟨t,ht,hk,_⟩ := FrickeCartan.root_count R
  rw [Subspace.dual_finrank_eq] at hk
  have he := FrickeCartan.dimension_eq_roots H
  rw [← Fintype.card_coe] at he
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H.root by omega)
  have hz : finrank ℂ H ≠ 0 := by
    intro h
    haveI : Subsingleton (Module.Dual ℂ H) :=
      Module.finrank_zero_iff.mp (by rw [Subspace.dual_finrank_eq,h])
    exact R.ne_zero j (Subsingleton.elim _ _)
  omega

theorem compl_dim (hs : D.s = 6) (hJ : IsAtom J) :
    finrank ℂ (D.idealCoordinates J.killingCompl) = 3 := by
  have h := coordinates_compl D J
  have he := Submodule.finrank_sup_add_finrank_inf_eq (D.idealCoordinates J) (D.idealCoordinates J.killingCompl)
  rw [h.sup_eq_top,h.inf_eq_bot,finrank_top,finrank_bot,finrank_pi,Fintype.card_fin,
    atom_three D J (by omega) hJ] at he
  omega

theorem compl_atom (hs : D.s = 6) (hJ : IsAtom J) : IsAtom J.killingCompl := by
  have hd := compl_dim D J hs hJ
  rw [coordinates_dim] at hd
  letI := D.isSemisimple_movingLie ℂ
  rcases eq_bot_or_exists_atom_le J.killingCompl with h|⟨K,hK,h⟩
  · rw [h] at hd
    change finrank ℂ (⊥ : Submodule ℂ (D.movingLie ℂ)) = 3 at hd
    simp at hd
  have hk := atom_three D K (by omega) hK
  rw [coordinates_dim] at hk
  have he : K.toSubmodule = J.killingCompl.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq h (hk.trans hd.symm)
  exact (LieSubmodule.toSubmodule_injective he) ▸ hK

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
