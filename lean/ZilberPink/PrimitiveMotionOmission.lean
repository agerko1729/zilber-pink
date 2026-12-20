import ZilberPink.PrimitiveMotionPartition
import ZilberPink.PrimitiveMotionSum

/-!
# Induction on the dimension of the monodromy Lie algebra
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix AffineLine PathCover Infinitesimal Equations.Filtered Tannakian Arithmetic ConjugateReturn
namespace PrimitiveMotion
variable {P : Finset ℂ} {r s t : ℕ} {z : Space P} {V : Variation (model P) r} {W : Variation (model P) s}

open EllipticMotion ScottMotion

theorem of_partition (D : V.LiePartition (A:=ClosedFamily.plane P) z)
    (hs : OmitsDisks D.first.variation (planePoint z)) (ht : OmitsDisks D.second.variation (planePoint z)) :
    OmitsDisks V (planePoint z) := by
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth (smooth P) z
  apply (omits_iff_moving M).mpr
  have he : D.s+D.t = M.s := D.ranks.trans M.rank_eq.symm
  have hu := M.loopInclusion_sum (A:=ClosedFamily.plane P) D.first D.second D.full
  exact (omission_of_equal_rank he (hu.equalLoopTraces_of_rank he)).mp (omits_sum (V:=D.first.variation) (W:=D.second.variation) rfl hs ht)

/-- On a fixed plane, it suffices to test full weight-zero systems
with no proper rational adjoint subspace up to a specified rank. -/
def Through (P : Finset ℂ) (z : Space P) (n : ℕ) : Prop :=
  ∀ r (V : Variation (model P) r), 3 ≤ r → r ≤ n → V.weight = 0 → V.FullMonodromyLie (smooth P) z →
    V.monodromyDimension z = r → V.NoProperAdjointSubspace (A:=ClosedFamily.plane P) z → OmitsDisks V (planePoint z)

theorem Through.full {n : ℕ} (h : Through P z n) (hr : r ≤ n)
    (hw : V.weight = 0) (hf : V.FullMonodromyLie (smooth P) z) (he : V.monodromyDimension z = r) :
    OmitsDisks V (planePoint z) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hl : r ≤ 2
    · exact of_rank_le_two V hl _
    by_cases hV : V.NoProperAdjointSubspace (A:=ClosedFamily.plane P) z
    · exact h _ V (by omega) hr hw hf he hV
    obtain ⟨D⟩ := Variation.exists_partition hV
    have ha := D.ranks.trans he
    have hs : D.s < r := by have := D.tpos;omega
    have ht : D.t < r := by have := D.spos;omega
    apply of_partition D
    · exact @ih D.s hs D.first.variation (hs.le.trans hr) D.first.weighted.weight
        (D.first.fullLie_of_monodromy_le (A:=ClosedFamily.plane P) (le_sup_left.trans D.full.le))
        (D.first.monodromyDimension_of_split (A:=ClosedFamily.plane P) D.second D.full D.disjoint)
    exact @ih D.t ht D.second.variation (ht.le.trans hr) D.second.weighted.weight
      (D.second.fullLie_of_monodromy_le (A:=ClosedFamily.plane P) (le_sup_right.trans D.full.le))
      (D.second.monodromyDimension_of_split (A:=ClosedFamily.plane P) D.first ((sup_comm _ _).trans D.full) D.disjoint.symm)

theorem Through.omits {n : ℕ} (h : Through P z n) (hr : V.monodromyDimension z ≤ n) (w : punctured P) :
    OmitsDisks V w := by
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth (smooth P) z
  refine omitsDisks_change (x:=planePoint z) ((omits_iff_moving M).mpr ?_) w
  exact h.full (V:=M.moving.variation) (M.rank_eq.le.trans hr) M.moving.weighted.weight M.fullLie (M.moving_rank_at (A:=ClosedFamily.plane P) z)

end PrimitiveMotion
end
end ZilberPink.Fuchsian
