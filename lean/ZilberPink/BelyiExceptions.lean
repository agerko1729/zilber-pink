import ZilberPink.BelyiCurves
import ZilberPink.NFMonodromy
import ZilberPink.LowDomainOptima

/-!
# Equivalent point test on the three-punctured sphere
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

open ThreePointOptima
local notation "L" => base {0,1}

/-- Only a drop of two or more in orbit dimension is tested.
Rank, period dimension and monodromy dimension remove automatic cases. -/
theorem threePointOptima_iff_exceptions :
    ThreePointOptima ↔ ∀ W : WeightedVariation (L).M 0,
      4 ≤ W.r → W.V.data.p (whole (L).X) = 1 → 2 ≤ W.V.data.a (whole (L).X) →
      (∀ z, 4 ≤ W.V.monodromyDimension z) →
      {x | W.V.pointOrbitRank x + 2 ≤ W.V.data.a (whole (L).X)}.Finite := by
  have hd : sdim (whole (L).X) ≤ 1 := (AffineLine.sdim_whole _).le
  have he : inside (univ : Set (L).X) = univ := eq_univ_of_forall (fun _ => subset_univ _)
  constructor
  · intro h W _ _ _ _
    exact (W.V.exceptionalPoints_iff_optima_curve (L).smooth hd).mpr (he ▸ h W)
  intro h
  change ∀ W : WeightedVariation (L).M 0, (optima W.V.data.e (inside univ)).Finite
  intro W
  by_cases hr : 4 ≤ W.r
  swap
  · exact W.V.finite_optima_low_rank (by omega) isClosed_univ
  by_cases ha : 2 ≤ W.V.data.a (whole (L).X)
  swap
  · exact W.V.finite_optima_of_domain_le_one (by omega) isClosed_univ
  by_cases hm : ∀ z, 4 ≤ W.V.monodromyDimension z
  swap
  · push Not at hm
    obtain ⟨z,hz⟩ := hm
    exact W.V.finiteOptima_of_orbitSpread (W.V.spread_of_small_monodromy (L).smooth z (by omega)) _ isClosed_univ
  by_cases hp : W.V.data.p (whole (L).X) = 1
  · rw [he]
    exact (W.V.exceptionalPoints_iff_optima_curve (L).smooth hd).mp (h W hr hp ha hm)
  have hu := (W.V.period_le_sdim _).trans hd
  have hl : 0 ≤ W.V.data.p (whole (L).X) := Int.natCast_nonneg _
  have hz : W.V.data.p (whole (L).X) = 0 := by omega
  have hv : W.V.OrbitSpreadLE univ 1 := by
    intro x _ y _
    have hc := W.V.pointOrbitRank_eq_of_chosen (z := x) le_rfl
      (W.V.chosenPeriodMap_constant_on le_rfl (L).smooth hz (mem_univ x) (mem_univ y))
    omega
  exact W.V.finiteOptima_of_orbitSpread hv _ isClosed_univ

end
end ZilberPink.Coordinates
