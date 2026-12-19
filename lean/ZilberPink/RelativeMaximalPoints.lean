import ZilberPink.MaximalPointDrops

/-!
# Points maximal among the strict source-defect drops inside a closed input
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

def maximalDropsIn (Y : Subvariety A.X) : Set A.X :=
  {x ∈ (Y : Set A.X) | V.data.e (point x) < V.data.e Y ∧
    ∀ Z ≤ Y, x ∈ (Z : Set A.X) → V.data.e Z < V.data.e Y → Z = point x}

theorem maximalDropsIn_optimal {Y : Subvariety A.X} {x : A.X} (hx : x ∈ V.maximalDropsIn Y) :
    point x ∈ optima V.data.e (inside (Y : Set A.X)) := by
  refine ⟨singleton_subset_iff.mpr hx.1,fun Z hz hlt => lt_of_not_ge fun he => ?_⟩
  exact hlt.ne' (hx.2.2 Z hz (hlt.le rfl) (he.trans_lt hx.2.1))

theorem finite_maximalDropsIn (h : V.FiniteOptima) (Y : Subvariety A.X) :
    (V.maximalDropsIn Y).Finite := by
  have hi : Injective (point : A.X → Subvariety A.X) := by
    intro x y he
    have hm : x ∈ (point y : Set A.X) := he ▸ (show x ∈ (point x : Set A.X) from rfl)
    exact hm
  exact ((h _ Y.isClosed).preimage hi.injOn).subset fun x hx => V.maximalDropsIn_optimal hx

theorem not_dense_of_finite_maximalDropsIn (Y : Subvariety A.X) (h : (V.maximalDropsIn Y).Finite) :
    ¬ (Y : Set A.X) ⊆ closure (V.maximalDropsIn Y) := by
  rw [h.isClosed.closure_eq]
  intro hh
  obtain ⟨x,hx,he⟩ := (V.domain_isGreatest Y).1
  have ha := (hh hx).2.1
  rw [V.source_defect_point,he,source_defect_sdim] at ha
  have ht : 0 ≤ sdim Y := Int.natCast_nonneg _
  omega

end Variation
end
end ZilberPink.Coordinates
