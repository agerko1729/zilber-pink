import ZilberPink.PermutedSpinPrimitive
import ZilberPink.PermutedBlocksQuadratic
import ZilberPink.PrimitiveMotionList
import ZilberPink.MotionSpectrumFixed

/-!
# One rational ternary ideal and tests of smaller monodromy dimension

Without irreducibility a rational adjoint partition reduces the tests
to dimensions at most the original monodromy dimension minus three.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine Module ScottMotion PathCover Infinitesimal.Equations.Filtered
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}

theorem three_le_monodromyDimension (hp : 0 < V.monodromyDimension z) : 3 ≤ V.monodromyDimension z := by
  by_contra! hn
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) z
  have hd := D.rank_eq
  obtain ⟨K,hK⟩ := exists_atom D (by omega)
  have he := (D.idealCoordinates K).finrank_le
  rw [atom_three D K (by omega) hK,finrank_pi,Fintype.card_fin] at he
  omega

theorem omits_of_ternaryIdeal {w : punctured P} (D : V.MonodromySplit (smooth P) (ClosedFamily.mark w))
    (h : HasTernaryIdeal D) (ht : PrimitiveMotion.BoundedTest P w (D.s - 3)) : OmitsDisks V w := by
  by_cases hv : V.NoProperAdjointSubspace (A:=ClosedFamily.plane P) (ClosedFamily.mark w)
  · exact omits_ternary D (ternary_of_irreducible D (D.rationallyIrreducible (A:=ClosedFamily.plane P) hv) h) w
  obtain ⟨K⟩ := Variation.exists_partition hv
  have ha := K.ranks.trans D.rank_eq.symm
  have hs := K.first.monodromyDimension_of_split (A:=ClosedFamily.plane P) K.second K.full K.disjoint
  have hu := K.second.monodromyDimension_of_split (A:=ClosedFamily.plane P) K.first
    ((sup_comm _ _).trans K.full) K.disjoint.symm
  have h₁ := three_le_monodromyDimension (hs.symm ▸ K.spos)
  have h₂ := three_le_monodromyDimension (hu.symm ▸ K.tpos)
  refine omitsDisks_change (PrimitiveMotion.of_partition K ?_ ?_) w
  · exact ht.through.omits (V:=K.first.variation) (hs.le.trans (by omega)) _
  exact ht.through.omits (V:=K.second.variation) (hu.le.trans (by omega)) _

theorem arithmetic_ternary (D : V.MonodromySplit (smooth P) z) (h : TernaryIdeals D)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) : ArithmeticConnection V :=
  (arithmetic_iff_omissions hp (defaultMark_algebraic P)).mpr (omits_ternary D h (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
