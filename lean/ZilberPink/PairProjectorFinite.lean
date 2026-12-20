import ZilberPink.PairProjectorDense

/-!
# Finite optima give a uniform denominator for one pair at each strict point drop
-/

namespace ZilberPink.Coordinates.PairProjector

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation GradingProjector
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

variable {w : ℤ} {Y : Subvariety B.X} {S T : Set B.X} {x : B.X}
local notation "W" => WeightedVariation B.M w
variable {L : List (WeightedVariation B.M w)}

open PointExcess
variable {arith : Prop}

theorem of_optima (H : Set (Subvariety B.X)) (hs : H ⊆ inside (Y : Set B.X))
    (hf : (optima (sum L).V.data.e H).Finite)
    (ht : ∀ x ∈ PointExcess.drops arith (sum L).V Y 1, point x ∈ H) :
    Bound (B:=B) L Y (PointExcess.drops arith (sum L).V Y 1) := by
  classical
  let V := (sum L).V
  have he (Z : Subvariety B.X) : ∃ N, Z ≤ Y → V.data.a Z < V.data.a Y →
      ∀ x ∈ (Z : Set B.X), Witness (B:=B) L Y x N := by
    by_cases h : Z ≤ Y ∧ V.data.a Z < V.data.a Y
    · obtain ⟨M,hM⟩ := of_orbit_drop (B:=B) (L:=L) h.1 h.2
      exact ⟨M,fun _ _ => hM⟩
    exact ⟨0,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose M hM using he
  obtain ⟨N,hN⟩ := (hf.image M).bddAbove
  refine ⟨N,fun x hx => ?_⟩
  have hm := sdim_strictMono B.smooth.1
  obtain ⟨Z,hZ,hxZ,he⟩ := exists_optimal_above sdim V.data.e H (sdim Y)
    (fun _ h => hm.monotone (hs h)) (fun _ _ _ _ h => hm h) (ht x hx)
  have hl := hm.monotone (hs hZ.1)
  have hr : 1 ≤ V.data.e Y - V.pointOrbitRank x := hx.2.2
  rw [V.source_defect_point,Variation.source_defect_sdim] at he
  rw [Variation.source_defect_sdim] at hr
  exact (hM Z (hs hZ.1) (by omega) x (hxZ rfl)).mono (hN ⟨Z,hZ,rfl⟩)

theorem of_finite (hf : (sum L).V.FiniteOptima) (Y : Subvariety B.X) :
    Bound (B:=B) L Y (PointExcess.drops arith (sum L).V Y 1) :=
  of_optima _ Subset.rfl (hf _ Y.isClosed) (fun _ hx => singleton_subset_iff.mpr hx.1)

theorem of_arithmetic (hf : CMSweep.ArithmeticCompetitors (S:=B) (sum L).V) (Y : Subvariety B.X) :
    Bound (B:=B) L Y (PointExcess.drops True (sum L).V Y 1) :=
  of_optima (CMSweep.arithmeticInside B Y) (fun _ h => h.1) (hf _ Y.isClosed)
    (fun _ hx => ⟨singleton_subset_iff.mpr hx.1,hx.2.1 trivial⟩)

end
end ZilberPink.Coordinates.PairProjector
