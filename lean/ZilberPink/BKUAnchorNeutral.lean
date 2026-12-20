import ZilberPink.BKUFieldProjector
import ZilberPink.HodgeBasisSemantics
import ZilberPink.MXSlots

/-!
# Simultaneous persistence at an anchor of maximal orbit rank

On every local branch through a point of maximal orbit rank,
the nearby point groups are contained in the central group.
In weight zero this gives a single neighborhood for all integral
classes of type (0,0). Passing twice to endomorphisms preserves
orbit ranks, so the same assertion holds there in any original
weight.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor GradingProjector

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {x i : B.X} {Y : Subvariety B.X}

theorem near_integral_neutral (hw : V.weight = 0) (hx : x ∈ (Y : Set B.X)) (hi : x ∈ V.patch i)
    (hm : V.pointOrbitRank x = V.data.a Y) :
    B.M.Near x (fun y => y ∈ (Y : Set B.X) → ∀ v : Vec r,
      IntegralVec v → v ∈ piece V.label (V.H i x) 0 → v ∈ piece V.label (V.H i y) 0) := by
  have hg := V.group_of_max_orbit_smooth B.smooth hx hm
  refine (V.near_markedGroup_of_max_smooth B.smooth hi hg).mono ?_
  intro y hy hY v hv h₀
  obtain ⟨hj,hle⟩ := hy hY
  have ha := V.polarized i x hi
  have hb := V.polarized i y hj
  have h := hodgeVectors_antitone hb ha hle 1 1 0
  rw [hw] at h
  have hc : singleWord v ∈ hodgeVectors 0 V.label (V.H i x) 1 1 0 :=
    ⟨integral_singleWord hv, (balanced_single ha.basis v).mpr h₀, fun _ _ => zero_mul _⟩
  exact (balanced_single hb.basis v).mp (h hc).2.1

theorem near_end_neutral (hx : x ∈ (Y : Set B.X)) (hm : V.pointOrbitRank x = V.data.a Y) :
    B.M.Near x (fun y => y ∈ (Y : Set B.X) → ∀ v : Vec ((r*r)*(r*r)), IntegralVec v →
      v ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x x) 0 →
      v ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x y) 0) := by
  let W := V.endomorphisms.endomorphisms
  apply W.near_integral_neutral rfl hx (W.covers x)
  simpa only [W, endomorphisms_pointOrbitRank, endomorphisms_orbit] using hm

theorem near_projector_neutral (hb : B.M.StableOverAlgebraics)
    (hm : V.pointOrbitRank x = V.data.a (hb.envelope (ZilberPink.point x))) :
    B.M.Near x (fun y => y ∈ (hb.envelope (ZilberPink.point x) : Set B.X) →
      ∀ v : Vec ((r*r)*(r*r)), IntegralVec v →
        v ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x x) 0 →
        v ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x y) 0) :=
  V.near_end_neutral (hb.le_envelope (ZilberPink.point x) (mem_singleton x)) hm

end ZilberPink.Coordinates.Variation
