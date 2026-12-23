import ZilberPink.Isolation.Sections
import ZilberPink.TernaryHeight.Envelopes

/-!
# Propagating pair bounds from finitely many sections
-/

/-!
## Uniform pair-projector bounds on common sections

For a fixed list of variations, one marked point on each
subvariety in a family suffices to test the existence of a
uniform bound on the union. The marks come from the common
sections. This transfer uses no field-of-definition premise.
-/

namespace ZilberPink.Coordinates.RankSections

open Set WeightedVariation OrbitLoss
noncomputable section
variable {B : ModelObj} {w : ℤ} (L : List (WeightedVariation B.M w)) (Y : Subvariety B.X)
local notation "V" => WeightedVariation.V (sum L)
local notation "Var" => Subvariety B.X
variable {F G : Set (Subvariety B.X)} {f : Subvariety B.X → B.X}

/-- The bound on the whole union may differ from the bound on
its marks. Neither injectivity nor finiteness of the sections
is needed for this equivalence. -/
theorem bound_iff_marked (hm : ∀ W ∈ G, ∃ T, Section V Y W T (f W)) :
    PairProjector.Bound (B := B) L Y (locus G) ↔ PairProjector.Bound L Y (f '' G) := by
  letI := B.M.noetherian
  have he : f '' G ⊆ (Y : Set B.X) := by
    rintro _ ⟨W, hw, rfl⟩
    obtain ⟨_, hs⟩ := hm W hw
    exact hs.member.1 hs.cut.mem_member
  constructor
  · intro hb
    refine hb.subset ?_
    rintro _ ⟨W, hw, rfl⟩
    obtain ⟨_, hs⟩ := hm W hw
    exact mem_iUnion₂.mpr ⟨W, hw, hs.cut.mem_member⟩
  intro hb
  let H := maximalMembers (inside (closure (f '' G)))
  have hH : H.Finite := finite_maximalMembers_inside isClosed_closure
  letI := hH.to_subtype
  have hr (Z : H) : ∃ R ∈ relative V Y, Z.val ≤ R ∧ (sum L).V.data.a R < (sum L).V.data.a Y := by
    have hle : Z.val ≤ Y := Z.property.1.trans (closure_minimal he Y.isClosed)
    obtain ⟨R, hR, hzr, ha⟩ := exists_relative V hle
    exact ⟨R, hR, hzr, ha.trans_lt (PairProjector.Bound.component_drop L Y hb he Z.property)⟩
  choose R hR hz ha using hr
  have hbound : PairProjector.Bound (B := B) L Y (locus (range R)) := by
    refine PairProjector.Bound.biUnion (finite_range R) ?_
    rintro _ ⟨Z, rfl⟩
    exact PairProjector.of_orbit_drop (hR Z).1 (ha Z)
  refine hbound.subset ?_
  intro x hx
  obtain ⟨W, hw, hxW⟩ := mem_iUnion₂.mp hx
  obtain ⟨_, hs⟩ := hm W hw
  obtain ⟨Z, hZ, hle⟩ := exists_maximal_inside isClosed_closure
    (show point (f W) ∈ inside (closure (f '' G)) from
      singleton_subset_iff.mpr (subset_closure (mem_image_of_mem _ hw)))
  let i : H := ⟨Z, hZ⟩
  have hwr := hs.minimal (R i) (hR i) (hz i (hle rfl))
  exact mem_iUnion₂.mpr ⟨R i, mem_range_self i, hwr hxW⟩

/-- At an isolated strict drop, any low-rank component through
the point contained in the input is the singleton itself. -/
theorem bound_isolated_iff :
    PairProjector.Bound (B := B) L Y (isolatedDrops V Y) ↔ (isolatedDrops V Y).Finite := by
  letI := B.M.noetherian
  let E := isolatedDrops V Y
  have he : E ⊆ (Y : Set B.X) := fun _ h => h.1
  constructor
  · intro hb
    let H := maximalMembers (inside (closure E))
    have hH : H.Finite := finite_maximalMembers_inside isClosed_closure
    have hi : Function.Injective (point : B.X → Var) := fun _ _ h => h.le rfl
    refine (hH.preimage hi.injOn).subset ?_
    intro x hx
    obtain ⟨Z, hZ, hle⟩ := exists_maximal_inside isClosed_closure
      (show point x ∈ inside (closure E) from singleton_subset_iff.mpr (subset_closure hx))
    have ha := PairProjector.Bound.component_drop L Y hb he hZ
    have hzy : Z ≤ Y := hZ.1.trans (closure_minimal he Y.isClosed)
    change point x ∈ H
    rwa [← hx.2.2 Z hzy (hle rfl) ha]
  intro hf
  have hb : PairProjector.Bound (B := B) L Y (⋃ x ∈ E, {x}) := by
    refine PairProjector.Bound.biUnion hf ?_
    intro x hx
    have hl : point x ≤ Y := singleton_subset_iff.mpr hx.1
    exact PairProjector.of_orbit_drop hl (by rw [Variation.domain_point]; exact hx.2.1)
  exact hb.subset fun x hx => mem_iUnion₂.mpr ⟨x, hx, rfl⟩

variable {L Y}

theorem Sections.bound_of_points (h : Sections V Y F) (ha : G ⊆ relative V Y)
    (P : Var → Set B.X) (hp : ∀ T ∈ F, PairProjector.Bound (B := B) L T (P T))
    (ht : ∀ W ∈ G, ∀ T ∈ F, ∀ x, Section V Y W T x → x ∈ P T) :
    PairProjector.Bound (B := B) L Y (locus G) := by
  obtain ⟨hf, hF, f, _, hm⟩ := h
  have hmark : ∀ W ∈ G, ∃ T, Section V Y W T (f W) := by
    intro W hw
    obtain ⟨T, _, hs⟩ := hm W (ha hw)
    exact ⟨T, hs⟩
  apply (bound_iff_marked L Y hmark).mpr
  have hb : PairProjector.Bound (B := B) L Y (⋃ T ∈ F, P T) := by
    refine PairProjector.Bound.biUnion hf ?_
    intro T hT
    obtain ⟨N, hN⟩ := hp T hT
    have he := (PairDrop.eq_iff (B := B) L (hF T hT).1).mp (hF T hT).2.1
    refine ⟨N, fun x hx => ?_⟩
    obtain ⟨U, hU, W, hW, hw⟩ := hN x hx
    rw [he U hU W hW] at hw
    exact ⟨U, hU, W, hW, hw⟩
  refine hb.subset ?_
  rintro _ ⟨W, hw, rfl⟩
  obtain ⟨T, hT, hs⟩ := hm W (ha hw)
  exact mem_iUnion₂.mpr ⟨T, hT, ht W hw T hT (f W) hs⟩

theorem Sections.bound_excessive (h : Sections V Y F)
    (hp : ∀ T ∈ F, PairProjector.Bound (B := B) L T ((sum L).V.maximalDropsIn T)) :
    PairProjector.Bound (B := B) L Y (locus (excessive V Y)) := by
  have hb := h.bound_of_points (G := maximalMembers (excessive V Y))
    (fun _ hw => relative_of_optimal (optimal_of_excessive hw)) _ hp (fun _ hw _ _ _ hs => hs.maximal_source hw)
  refine hb.subset ?_
  intro x hx
  obtain ⟨W, hw, hxW⟩ := mem_iUnion₂.mp hx
  have inc := sdim_strictMono B.smooth.1
  obtain ⟨Z, hz, hle⟩ := exists_maximal_above sdim (excessive V Y) (sdim Y)
    (fun _ he => inc.monotone he.1) (fun _ _ _ _ hl => inc hl) hw
  exact mem_iUnion₂.mpr ⟨Z, hz, hle hxW⟩

/-- Closedness of the entire relative strict locus is equivalent
to a uniform pair bound on isolated strict drops in each of the
finitely many selected sections. -/
theorem Sections.closed_iff_bound (h : Sections V Y F) :
    IsClosed (rankBelow V ((sum L).V.data.a Y) ∩ (Y : Set B.X)) ↔
      ∀ T ∈ F, PairProjector.Bound (B := B) L T (isolatedDrops V T) := by
  rw [h.closed_iff]
  constructor
  · intro hf T hT
    rw [bound_isolated_iff, isolatedDrops, (h.2.1 T hT).2.1]
    exact hf T hT
  intro hb T hT
  rw [← (h.2.1 T hT).2.1]
  exact (bound_isolated_iff L T).mp (hb T hT)

theorem Sections.strict_iff_bound (h : Sections (B := B) V (whole B.X) F) :
    IsClosed (strictDrops (B := B) V) ↔
      ∀ T ∈ F, PairProjector.Bound (B := B) L T (isolatedDrops V T) := by
  rw [h.strict_iff]
  simp only [bound_isolated_iff]

end
end ZilberPink.Coordinates.RankSections
