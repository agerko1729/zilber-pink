import ZilberPink.ABKSolvable
import ZilberPink.NFMonodromy
import ZilberPink.AANLoopChange

/-!
# Solvable monodromy of a polarized variation

On a smooth irreducible model, virtually solvable monodromy
is finite. The same conclusion follows when the fundamental
group has a solvable subgroup of finite index.
-/

namespace ZilberPink.Coordinates

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

variable (V : Variation M r) (hs : M.Smooth) (z : X)

include hs in
theorem finite_monodromy_of_virtually_solvable {Δ : Subgroup (RationalChange r)} [IsSolvable Δ]
    (h : Δ ≤ V.monodromyGroup z) (hi : Δ.relIndex (V.monodromyGroup z) ≠ 0) :
    (V.monodromyGroup z : Set (RationalChange r)).Finite :=
  finite_of_perfect_virtually_solvable (V.monodromy_ideal hs z).2.2 h hi

include hs in
theorem finite_monodromy_of_solvable_loops (L : Subgroup (FundamentalGroup M.Points (M.point z)))
    [IsSolvable L] [L.FiniteIndex] : (V.monodromyGroup z : Set (RationalChange r)).Finite := by
  let ρ := V.loopChange z
  have he : (⊤ : Subgroup L).map (ρ.comp L.subtype) = L.map ρ := by
    rw [← Subgroup.map_map, show (⊤ : Subgroup L).map L.subtype = L by ext; simp]
  have hh : L.map ρ ≤ V.monodromyGroup z := by
    rw [← V.loopChange_top z]
    exact Subgroup.map_mono le_top
  apply finite_of_perfect_solvable_image (ρ.comp L.subtype) (V.monodromy_ideal hs z).2.2
  rw [he, lie_matrixClosure_eq hh (V.index_loopChange z L)]

end Variation

namespace ProjectiveModel

variable (M)

/-- Every polarized integral variation on the model has period rank zero. -/
def ConstantPeriods : Prop :=
  ∀ {r : ℕ} (V : Variation M r), V.data.p (whole X) = 0

theorem constantPeriods_of_solvable_loops (hs : M.Smooth) (z : X)
    (L : Subgroup (FundamentalGroup M.Points (M.point z))) [IsSolvable L] [L.FiniteIndex] :
    M.ConstantPeriods :=
  fun V => V.period_eq_zero_of_finite_monodromy_smooth hs (V.finite_monodromy_of_solvable_loops hs z L)

theorem constantPeriods_of_finite_loops (hs : M.Smooth) (z : X)
    [Finite (FundamentalGroup M.Points (M.point z))] : M.ConstantPeriods := by
  intro r V
  apply V.period_eq_zero_of_finite_monodromy_smooth (z := z) hs
  rw [← V.loopChange_top z]
  exact (finite_range (V.loopChange z)).subset (fun _ ⟨g,_,he⟩ => ⟨g,he⟩)

theorem constantPeriods_of_simplyConnected (hs : M.Smooth) [SimplyConnectedSpace M.Points] : M.ConstantPeriods := by
  let z := Classical.arbitrary X
  haveI : Subsingleton (FundamentalGroup M.Points (M.point z)) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient (M.point z) (M.point z)))
  intro r V
  exact M.constantPeriods_of_finite_loops hs z V

end ProjectiveModel
end ZilberPink.Coordinates
