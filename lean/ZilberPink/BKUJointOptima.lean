import ZilberPink.BKUJointList
import ZilberPink.BKUFieldOptimum
import ZilberPink.BKUAnchorSpecials

/-!
# Testing descent and optimality after deleting summands
-/

namespace ZilberPink.Coordinates.JointCentralizer

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation Classical
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X)
local notation "W" => WeightedVariation B.M w

variable (L : List (WeightedVariation B.M w))

/-- Only pairs from the retained list can obstruct descent of a
special subvariety. This includes pairing a term with itself. -/
theorem special_defined_iff (hY : Y ∈ (sum L).V.pathSpecial) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) ↔
      ∀ U ∈ remaining hb Y L, ∀ T ∈ remaining hb Y L,
        (U.plus T).V.data.a Y = (U.plus T).V.data.a (hb.envelope Y) := by
  rw [(sum L).V.pathSpecial_defined_iff_envelope hb hY,
    ←PairDrop.eq_iff (remaining hb Y L) (hb.le_envelope Y)]
  have he := gain_remaining hb Y L
  unfold gain Variation.envelopeGain at he
  omega

theorem increment_eq {K : List W} (hk : K ⊆ L) (he : gain hb Y L = gain hb Y K)
    {Z : Subvariety B.X} (h₁ : Y ≤ Z) (h₂ : Z ≤ hb.envelope Y) :
    (sum L).V.data.a Z - (sum L).V.data.a Y = (sum K).V.data.a Z - (sum K).V.data.a Y := by
  have h : (sum L).V.LocalHodgeRepresentation (sum K).V :=
    representation_sum K fun _ ht => (quotient_of_mem (hk ht)).representation
  have hl := h.increment B.smooth h₁
  have hr := h.increment B.smooth h₂
  unfold gain Variation.envelopeGain at he
  omega

variable {A : Set B.X}

/-- Optimality for the joint system restricts to optimality for
the smaller system inside the arithmetic envelope of Y. -/
theorem optimum_retained {K : List W} (hk : K ⊆ L) (hh : remaining hb Y L ⊆ K)
    (ha : Chow.DefinedOverAlgebraics B.M.chow A) (hy : Y ∈ optima (sum L).V.data.e (inside A)) :
    Y ∈ optima (sum K).V.data.e (inside (hb.envelope Y : Set B.X)) := by
  have hs : (hb.envelope Y : Set B.X) ⊆ A := B.M.arithmeticClosure_minimal ha hy.1
  refine ⟨hb.le_envelope Y,fun Z hz hlt => ?_⟩
  have hd := hy.2 Z (Subset.trans hz hs) hlt
  have he := increment_eq hb Y L hk (gain_eq_of_retained hb Y hk hh) hlt.le hz
  simp only [Variation.source_defect_sdim] at hd ⊢
  omega

theorem optimum_remaining (ha : Chow.DefinedOverAlgebraics B.M.chow A)
    (hy : Y ∈ optima (sum L).V.data.e (inside A)) :
    Y ∈ optima (sum (remaining hb Y L)).V.data.e (inside (hb.envelope Y : Set B.X)) :=
  optimum_retained hb Y L (fun _ h => ((mem_remaining hb Y L _).mp h).1) (fun _ h => h) ha hy

theorem gain_large (ha : Chow.DefinedOverAlgebraics B.M.chow A)
    (hy : Y ∈ optima (sum L).V.data.e (inside A)) (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    1 ≤ sdim (hb.envelope Y) - sdim Y ∧ sdim (hb.envelope Y) - sdim Y < gain hb Y (remaining hb Y L) := by
  rw [←gain_remaining]
  unfold gain Variation.envelopeGain
  obtain ⟨h₁,h₂⟩ := (sum L).V.optimum_envelope_gap hb ha hy hn
  omega

end
end ZilberPink.Coordinates.JointCentralizer
