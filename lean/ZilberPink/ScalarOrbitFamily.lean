import ZilberPink.ScalarOrbitInteger
import ZilberPink.LowFamilyLift

/-! The geometric braid action on an integral variation in any fiber. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

open Energy.Characters Coordinates AffineLine

variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) (x : B)
    (V : Variation (model (D.X x).P) r) {S : Set (D.X x).G}
    (hg : Submonoid.closure S = ⊤) (hs : S.Finite)

include hg hs in
/-- No assumptions on the coefficient field, the size of the base, or
separation of the chosen parameter are needed. -/
theorem family_criteria :
    Criteria (ordinary (D.action x) (D.hodgeTrace x V)) S r (D.FiniteHodgeOrbit x V)
      (traceOrbit (D.action x) (D.hodgeTrace x V)).ncard :=
  integer_criteria _ _ (D.integralFiber x V) (fun w => (D.hodgeTrace_fiber x V w).symm) hg hs

include hg hs in
theorem vertical_iff_lifts (E : V.MonodromySplit (smooth _) (ClosedFamily.mark (D.X x).w)) :
    Nonempty (D.VerticalLift x V E) ↔ Lifting (ordinary (D.action x) (D.hodgeTrace x V)) S r :=
  (D.finite_iff_verticalLift x V E).symm.trans (family_criteria D x V hg hs).lifting

include hg hs in
theorem family_index_bound [LocPathConnectedSpace B] (hf : D.FiniteHodgeOrbit x V) :
    0 < (D.stabilizer (⟨x,D.hodgeTrace x V⟩ : (D.sheets ℤ).Total)).index ∧
      (D.stabilizer (⟨x,D.hodgeTrace x V⟩ : (D.sheets ℤ).Total)).index ≤ bound S r := by
  rw [D.index_eq_orbit]
  exact ⟨(ncard_pos hf).mpr ⟨_,mem_range_self 1⟩,(family_criteria D x V hg hs).size hf⟩

end
end ZilberPink.ScalarOrbit
