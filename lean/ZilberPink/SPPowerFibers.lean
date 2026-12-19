import ZilberPink.SPPowerInput
import ZilberPink.SPSliceComponents
import ZilberPink.SPDimension

/-!
# Components of slices of a power

For any permissible locus in a power, each slice in the last slot
is exactly a fiber of the first projection of the Segre product,
identified with a closed subset of the slot model. The permissible
relation need not be closed.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set FiberPower ProjectiveModel

variable (D B : ModelObj) (A : D.X → Set B.X) {w : ℤ} (W : WeightedVariation B.M w)
    (V : ∀ i, WeightedVariation (D.power B i).M w) {i : ℕ}

local notation "G" => PackedModels.family (packed D B) A W V

theorem forget_power_push (Y : Subvariety (D.power B (i + 1)).X) :
    (G).forget ((D.packed B).push (i + 1) Y) =
      (D.packed B).push i (((D.power B i).M.regular_fst B.M).imageClosure Y) :=
  (D.packed B).project_push A W V (i := i + 1) (j := i) (f := fun x => x.fst)
    ((D.power B i).M.regular_fst B.M) (.drop .all) (fun _ => rfl) Y

theorem sliceLoci_push {Y : Subvariety (D.power B (i + 1)).X}
    (hY : Y ∈ inside ((D.packed B).input A (i + 1))) (x : (D.power B i).X) :
    (G).sliceLoci ((D.packed B).push (i + 1) Y) (D.pack B i x) =
      B.sets '' inside ((D.power B i).M.segreSlice B.M Y x) := by
  ext S
  constructor
  · rintro ⟨⟨Z, _, rfl⟩, hs⟩
    refine ⟨Z, fun z hz => ?_, rfl⟩
    have h : D.pack B (i + 1) (Product.mk x z) ∈ (D.packed B).push (i + 1) Y :=
      hs ⟨D.pack B i x, rfl, z, hz, rfl⟩
    exact (D.pack_injective B (i + 1)).mem_set_image.mp h
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨⟨Z, ?_, rfl⟩, ?_⟩
    · exact fun z hz => ((D.input_succ B A i (Product.mk x z)).mp (hY (hZ hz))).2
    · rintro _ ⟨u, hu, z, hz, rfl⟩
      rw [mem_singleton_iff.mp hu]
      exact ⟨Product.mk x z, hZ hz, rfl⟩

theorem components_push {Y : Subvariety (D.power B (i + 1)).X}
    (hY : Y ∈ inside ((D.packed B).input A (i + 1))) (x : (D.power B i).X) :
    (G).components ((D.packed B).push (i + 1) Y) (D.pack B i x) =
      B.sets '' maximalMembers (inside ((D.power B i).M.segreSlice B.M Y x)) := by
  rw [Family.components, D.sliceLoci_push B A W V hY x, maximalMembers_image]

/-- A nonempty slice identifies a prefix of the right length. -/
private theorem exists_pack_of_component {Y : Subvariety (D.power B (i + 1)).X}
    {u : Points D.X B.X} {S : Set B.X}
    (hS : S ∈ (G).components ((D.packed B).push (i + 1) Y) u) :
    ∃ x : (D.power B i).X, D.pack B i x = u := by
  obtain ⟨⟨⟨Z, _, rfl⟩, h⟩, _⟩ := hS
  obtain ⟨z, hz⟩ := Z.isIrreducible.nonempty
  obtain ⟨v, _, hv⟩ := h (show extend u z ∈ FiberPower.step {u} (B.sets Z) from ⟨u, rfl, z, hz, rfl⟩)
  exact ⟨v.fst, congrArg (Projection.drop .all).run hv⟩

/-- One bound works for all prefixes, for each fixed locus in the power. -/
theorem bound_power_components {Y : Set (Points D.X B.X)} (hY : Y ∈ (G).power (i + 1)) :
    ∃ k : ℕ, ∀ u, ((G).components Y u).Finite ∧ ((G).components Y u).ncard ≤ k := by
  obtain ⟨Z, hZ, rfl⟩ := hY
  obtain ⟨k, hk⟩ := (D.power B i).M.bound_components_segreSlice B.M Z
  refine ⟨k, fun u => ?_⟩
  by_cases h : ((G).components ((D.packed B).push (i + 1) Z) u).Nonempty
  · obtain ⟨S, hS⟩ := h
    obtain ⟨x, rfl⟩ := exists_pack_of_component D B A W V hS
    rw [D.components_push B A W V hZ x, ncard_image_of_injective _ B.sets.injective]
    exact ⟨(hk x).1.image _, (hk x).2⟩
  · rw [not_nonempty_iff_eq_empty.mp h, ncard_empty]
    exact ⟨finite_empty, Nat.zero_le _⟩

/-- Each last-slot component has dimension at least the difference
of the dimensions before and after forgetting that slot. -/
theorem power_fiber_dim {Y : Set (Points D.X B.X)} {u : Points D.X B.X} {S : Set B.X}
    (hY : Y ∈ (G).power (i + 1)) (hS : S ∈ (G).components Y u) :
    (G).dim Y - (G).dim ((G).forget Y) ≤ (G).dimB S := by
  obtain ⟨Z, hZ, rfl⟩ := hY
  obtain ⟨x, rfl⟩ := exists_pack_of_component D B A W V hS
  rw [D.components_push B A W V hZ x] at hS
  obtain ⟨T, hT, rfl⟩ := hS
  let M := (D.power B i).M
  have hm : M.productVariety B.M (ZilberPink.point x) T ∈
      maximalMembers (inside (fiberIn Product.fst Z x)) :=
    (M.sliceEmbedding_components B.M Z x).subset ⟨T, hT, rfl⟩
  have hd := (M.regular_fst B.M).fiber_dim hm
  rw [M.sdim_productVariety, (D.power B i).point_dim, zero_add] at hd
  rw [D.forget_power_push B A W V Z, PackedModels.dim_push, PackedModels.dim_push]
  change _ ≤ (G).dimB (T : Set B.X)
  rw [PackedModels.dimB_coe]
  exact hd

end ZilberPink.Coordinates.ModelObj
