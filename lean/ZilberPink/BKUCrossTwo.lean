import ZilberPink.BKUCrossLocus
import ZilberPink.BKUCrossLoss

/-!
# Pulling back two-dimensional losses on a pair

Only the two detecting projections must be retained. The
input may be a singular subvariety of the smooth base.
-/

namespace ZilberPink.Coordinates.LineProduct

open Set AffineLine WeightedVariation
noncomputable section
open Classical
variable {B : ModelObj} {w : ℤ} (a b : Axis B w) (L : List (Axis B w)) (Y : Subvariety B.X)

def Axis.curvesTwo : Set (Subvariety ((model a.P).Product (model b.P))) :=
  {U | ((model a.P).regular_fst (model b.P)).imageClosure U = whole (Space a.P) ∧
    ((model a.P).regular_snd (model b.P)).imageClosure U = whole (Space b.P) ∧
    (a.external b).data.a U + 2 ≤ (a.external b).data.a (whole _)}

def doubleDrops : Set (Subvariety B.X) :=
  {Z | Z ≤ Y ∧ ∃ a ∈ L, ∃ b ∈ L, a.regular.imageClosure Z = a.regular.imageClosure Y ∧
    b.regular.imageClosure Z = b.regular.imageClosure Y ∧ (b.pull.plus a.pull).V.data.a Z + 2 ≤ (b.pull.plus a.pull).V.data.a Y}

def FiniteDoublePairs : Prop := ∀ a ∈ L, ∀ b ∈ L, (a.curvesTwo b).Finite

theorem doubleDrops_loss {Z : Subvariety B.X} (hz : Z ∈ doubleDrops L Y) :
    (sum (systems L)).V.data.a Z + 2 ≤ (sum (systems L)).V.data.a Y := by
  obtain ⟨hl, a, ha, b, hb, _, _, hd⟩ := hz
  have hi := (PairDrop.pair_representation (B := B) (systems L)
    (List.mem_map.mpr ⟨b, hb, rfl⟩) (List.mem_map.mpr ⟨a, ha, rfl⟩)).increment B.smooth hl
  omega

def Axis.componentsTwo : Set (Subvariety B.X) :=
  ⋃ U ∈ a.curvesTwo b, maximalMembers (inside ((Y : Set B.X) ∩ a.pair b ⁻¹' (U : Set ((model a.P).Product (model b.P)))))

theorem Axis.finite_componentsTwo (hf : (a.curvesTwo b).Finite) : (a.componentsTwo b Y).Finite := by
  letI := B.M.noetherian
  exact hf.biUnion (fun U _ => finite_maximalMembers_inside (Y.isClosed.inter (U.isClosed.preimage (a.pair_regular b).continuous)))

theorem doubleDrops_components {Z : Subvariety B.X} (hz : Z ∈ maximalMembers (doubleDrops L Y)) :
    ∃ a ∈ L, ∃ b ∈ L, Z ∈ a.componentsTwo b Y := by
  obtain ⟨⟨hl, a, ha, b, hb, h₁, h₂, hd⟩, hm⟩ := hz
  let C := (a.pair_regular b).imageClosure Z
  obtain ⟨hy, hc, _⟩ := a.drop_images b hl h₁ h₂ (by omega)
  have ht : C ∈ a.curvesTwo b := by
    rw [a.pair_rank, a.pair_rank, hy] at hd
    exact ⟨hc.1, hc.2.1, hd⟩
  refine ⟨a, ha, b, hb, mem_iUnion₂.mpr ⟨C, ht, fun x hx => ⟨hl hx, ?_⟩, ?_⟩⟩
  · exact show a.pair b x ∈ closure (a.pair b '' (Z : Set B.X)) from subset_closure ⟨x, hx, rfl⟩
  intro T hT hlt
  have hY : T ≤ Y := hT.trans inter_subset_left
  have he : (a.pair_regular b).imageClosure T = C := by
    refine le_antisymm ?_ (closure_mono (image_mono hlt.le))
    exact closure_minimal (image_subset_iff.mpr (hT.trans inter_subset_right)) C.isClosed
  have h₃ : a.regular.imageClosure T = a.regular.imageClosure Y := by
    rw [← a.fst_image b T, he, a.fst_image b Z, h₁]
  have h₄ : b.regular.imageClosure T = b.regular.imageClosure Y := by
    rw [← a.snd_image b T, he, a.snd_image b Z, h₂]
  apply hm T ⟨hY, a, ha, b, hb, h₃, h₄, ?_⟩ hlt
  rw [a.pair_rank, he, ← a.pair_rank b Z]
  exact hd

namespace FiniteDoublePairs

variable {L} (hf : FiniteDoublePairs L)
include hf

theorem finiteLocus : FiniteLocus (doubleDrops L Y) := by
  apply finiteLocus_of_finite_max B.smooth.1
  have h : {a | a ∈ L}.Finite := L.toFinset.finite_toSet.subset fun _ ha => List.mem_toFinset.mpr ha
  apply (h.biUnion fun a ha => h.biUnion fun b hb => a.finite_componentsTwo b Y (hf a ha b hb)).subset
  intro Z hz
  obtain ⟨a, ha, b, hb, he⟩ := doubleDrops_components L Y hz
  exact mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr ⟨b, hb, he⟩⟩

theorem projector_bound : PairProjector.Bound (B := B) (systems L) Y (locus (doubleDrops L Y)) := by
  obtain ⟨hm, he, _⟩ := hf.finiteLocus Y
  rw [he]
  apply PairProjector.Bound.biUnion hm
  intro Z hz
  have hi := doubleDrops_loss L Y hz.1
  exact PairProjector.of_orbit_drop (B := B) hz.1.1 (by omega)

end FiniteDoublePairs
end
end ZilberPink.Coordinates.LineProduct
