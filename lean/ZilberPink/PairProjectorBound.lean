import ZilberPink.GradingProjectorOptima
import ZilberPink.PairDropList

/-!
# Denominators of projectors supported on two summands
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

/-- A pair can include a repeated index, so the estimate also
handles a list consisting of just one system. -/
def Witness (L : List W) (Y : Subvariety B.X) (x : B.X) (N : ℕ) : Prop :=
  ∃ U ∈ L, ∃ V ∈ L, Cert (M:=B) (U.plus V).V x N ((U.plus V).V.data.a Y - 1)

def Bound (L : List W) (Y : Subvariety B.X) (T : Set B.X) : Prop :=
  ∃ N, ∀ x ∈ T, Witness (B:=B) L Y x N

theorem Witness.mono {M N : ℕ} (h : Witness (B:=B) L Y x M) (hn : M ≤ N) : Witness (B:=B) L Y x N := by
  obtain ⟨U,hu,V,hv,h⟩ := h
  exact ⟨U,hu,V,hv,h.mono hn le_rfl⟩

theorem Bound.subset (h : Bound (B:=B) L Y T) (he : S ⊆ T) : Bound (B:=B) L Y S :=
  ⟨h.choose,fun x hx => h.choose_spec x (he hx)⟩

theorem of_orbit_drop {Z : Subvariety B.X} (hle : Z ≤ Y) (h : (sum L).V.data.a Z < (sum L).V.data.a Y) :
    Bound (B:=B) L Y (Z : Set B.X) := by
  obtain ⟨U,hu,V,hv,hh⟩ := (PairDrop.lt_iff (B:=B) L hle).mp h
  obtain ⟨N,hN⟩ := uniform_cert (B:=B) (U.plus V).V Z
  exact ⟨N,fun x hx => ⟨U,hu,V,hv,(hN x hx).mono le_rfl (by omega)⟩⟩

theorem point_iff (hx : x ∈ (Y : Set B.X)) :
    (∃ N, Witness (B:=B) L Y x N) ↔ (sum L).V.pointOrbitRank x < (sum L).V.data.a Y := by
  letI := B.M.t1
  rw [←Variation.domain_point]
  have hl : point x ≤ Y := singleton_subset_iff.mpr hx
  constructor
  · rintro ⟨_,U,hu,V,hv,h⟩
    apply (PairDrop.lt_iff (B:=B) L hl).mpr
    refine ⟨U,hu,V,hv,?_⟩
    rw [Variation.domain_point]
    have hh := h.rank_le
    omega
  intro h
  obtain ⟨N,hN⟩ := of_orbit_drop (B:=B) hl h
  exact ⟨N,hN x rfl⟩

end
end ZilberPink.Coordinates.PairProjector
