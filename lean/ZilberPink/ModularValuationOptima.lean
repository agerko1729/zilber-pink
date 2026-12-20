import ZilberPink.ModularValuationGraph
import ZilberPink.DisjointCuspResidual
import ZilberPink.OrbitSpread

/-! Orbit spread and the two residual point tests on the modular curve. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp TriangleCusp ModelObj
variable {k : ℕ} {a c : Vec k} {Y : Subvariety (power k).X}

theorem Pattern.spread (H : Pattern a c) (hk : 3 ≤ k) :
    (joint k).V.OrbitSpreadLE (graph a c) 1 := by
  intro x _ y hy
  rw [rank_ordinary,rank_ordinary]
  have hu := parameterClasses_le (values (origin.slot line k) x)
  have hl := H.rank_bound (by simpa using hk) (mem_graph.mp hy)
  omega

theorem Pattern.optima_eq (H : Pattern a c) (hk : 3 ≤ k) (he : (Y : Set (power k).X) ⊆ graph a c) :
    optima (joint k).V.data.e (inside (Y : Set (power k).X)) = {Y} := by
  rw [(joint k).V.optima_eq_maximalMembers_of_componentOrbitSpread ((H.spread hk).mono he).components]
  ext Z
  rw [mem_singleton_iff]
  constructor
  · intro hz
    by_contra hn
    exact hz.2 Y Subset.rfl (lt_of_le_of_ne hz.1 hn)
  rintro rfl
  exact ⟨Subset.rfl,fun Z hZ hlt => hlt.not_ge hZ⟩

theorem Pattern.arithmeticPoints (H : Pattern a c) (hk : 3 ≤ k) (he : (Y : Set (power k).X) ⊆ graph a c) :
    (joint k).V.BoundsArithmeticPoints Y := by
  have hf : (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
    rw [H.optima_eq hk he]
    exact finite_singleton _
  exact (Variation.boundsDrops_of_finite hf).arithmeticPoints

theorem Pattern.coincidences_empty {a c : Vec 4} (H : Pattern a c) {Y : Subvariety (power 4).X}
    (he : (Y : Set (power 4).X) ⊆ graph a c) : coincidences Y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,h₁,h₂⟩
  rcases mem_graph.mp (he hx) with h | ⟨t,h⟩
  · exact (H.free_infinity h).2 0 1 (by decide) h₁
  exact h.four H (i:=0) (j:=1) (k:=2) (l:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁ h₂

end
end ZilberPink.Legendre.ModularValuation
