import ZilberPink.PairProjectorBound
import ZilberPink.PairGainDense

/-!
# A fixed pair-denominator bound prevents density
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

theorem Bound.nonDense (h : Bound (B:=B) L Y T) (ht : T ⊆ Y) : ¬ (Y : Set B.X) ⊆ closure T := by
  classical
  intro hd
  obtain ⟨N,hN⟩ := h
  let A := ↥L.toFinset
  let R := fun (u : A × A) => (u.1.val.plus u.2.val).V
  let E := fun u : A × A => {x ∈ T | Cert (M:=B) (R u) x N ((R u).data.a Y - 1)}
  have hh : (Y : Set B.X) ⊆ ⋃ u : A × A, closure (E u) := by
    refine hd.trans (closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_closure))
    intro x hx
    obtain ⟨U,hU,V,hV,hc⟩ := hN x hx
    let u : A × A := (⟨U,List.mem_toFinset.mpr hU⟩,⟨V,List.mem_toFinset.mpr hV⟩)
    exact mem_iUnion.mpr ⟨u,subset_closure ⟨hx,hc⟩⟩
  obtain ⟨u,hu⟩ := Cover.one_member Y.isIrreducible _ (fun _ => isClosed_closure) (fun _ hx => mem_iUnion.mp (hh hx))
  have he : GradingProjector.Bound (B:=B) (R u) Y (E u) := ⟨N,fun _ hx => hx.2⟩
  exact he.nonDense (fun _ hx => ht hx.1) hu

end
end ZilberPink.Coordinates.PairProjector
