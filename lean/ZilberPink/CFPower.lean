import ZilberPink.SPFamilyLaws
import ZilberPink.SPPowerArithmetic
import ZilberPink.ComparisonFamilies

/-!
# A comparison family from the actual high power

The graph and the finite cover on the slot model are identities.
The power presentation uses the inverse of packing on its image.
Only optimal graph estimates on the power of order one more
than the parameter dimension are required.
-/

namespace ZilberPink.Coordinates

open Set Topology

namespace PackedModels

variable {D B : Type} (P : PackedModels D B) (i : ℕ) (A : Set (P.base i).X)

/-- Unpack the tuples from the specified locus of this power. -/
noncomputable def powerCoordinates : PowerCoordinates (FiberPower.Points D B) (P.base i).X A where
  ambient := P.pack i '' A
  q := Function.invFun (P.pack i)
  injective := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ he
    rw [Function.leftInverse_invFun (P.inj i) x, Function.leftInverse_invFun (P.inj i) y] at he
    exact congrArg _ he
  image := by
    rw [image_image]
    exact (image_congr (fun x _ => Function.leftInverse_invFun (P.inj i) x)).trans (image_id' A)

theorem pull_powerCoordinates {Z : Subvariety (P.base i).X} (hZ : Z ∈ inside A) :
    (P.powerCoordinates i A).pull Z = P.push i Z := by
  ext u
  constructor
  · rintro ⟨⟨x, _, rfl⟩, hx⟩
    change Function.invFun (P.pack i) (P.pack i x) ∈ (Z : Set _) at hx
    rw [Function.leftInverse_invFun (P.inj i) x] at hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hZ hx, rfl⟩, ?_⟩
    change Function.invFun (P.pack i) (P.pack i x) ∈ (Z : Set _)
    rwa [Function.leftInverse_invFun (P.inj i) x]

end PackedModels

namespace ModelObj

variable (D B : ModelObj) (hD : D.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics)
    (R : D.X → Set B.X) {w : ℤ} (W : WeightedVariation B.M w)

noncomputable abbrev comparisonOrder : ℕ := (Order.height (whole D.X)).toNat + 1

variable {cost basisCost : Subvariety (D.power B D.comparisonOrder).X → ℕ}

/-- The variation and both costs are those of the actual high power. -/
noncomputable def arithmeticPowerOfEstimates
    (e : (D.joint B W D.comparisonOrder).V.OptimalGraphEstimates (D.power_stable B hD hB D.comparisonOrder)
      ((D.packed B).input R D.comparisonOrder) cost basisCost) : ArithmeticPower (D.powerFamily B R W) where
  X := (D.power B D.comparisonOrder).X
  n := (D.power B D.comparisonOrder).n
  r := (D.joint B W D.comparisonOrder).r
  M := (D.power B D.comparisonOrder).M
  smooth := (D.power B D.comparisonOrder).smooth
  stable := D.power_stable B hD hB D.comparisonOrder
  W := (D.joint B W D.comparisonOrder).V
  A := (D.packed B).input R D.comparisonOrder
  coordinates := (D.packed B).powerCoordinates D.comparisonOrder ((D.packed B).input R D.comparisonOrder)
  loci := image_congr fun Z hZ => (D.packed B).pull_powerCoordinates D.comparisonOrder _ hZ
  orbit Z hZ := by rw [PackedModels.pull_powerCoordinates _ _ _ hZ, PackedModels.a_push]
  dim Z hZ := by rw [PackedModels.pull_powerCoordinates _ _ _ hZ, PackedModels.dim_push]
  cost := cost
  basisCost := basisCost
  graphs := e

theorem comparisonFamily_of_power_estimates (hR : D.ClosedFamily B R) (t : D.X)
    (e : (D.joint B W D.comparisonOrder).V.OptimalGraphEstimates (D.power_stable B hD hB D.comparisonOrder)
      ((D.packed B).input R D.comparisonOrder) cost basisCost) : Nonempty (ComparisonFamily W.V (R t)) := by
  letI := B.M.noetherian
  letI : MulAction Unit B.X := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousConstSMul Unit B.X := ⟨fun _ => continuous_id⟩
  have hc : IsClosedMap (id : B.X → B.X) := fun _ ht => by rwa [image_id]
  have he (Z : Subvariety B.X) : Graph.embedding (IsEmbedding.id (X := B.X)) Z = (Z : Set B.X) := by
    rw [Graph.embedding_apply, image_id, Z.isClosed.closure_eq]
  have hq (Z : Subvariety B.X) : Cover.q id continuous_id hc Z = Z := SetLike.coe_injective (image_id _)
  refine ⟨{
    C := B.X
    K := Unit
    f := id
    continuous := continuous_id
    closed := hc
    onto := Function.surjective_id
    orbits := fun _ _ h => ⟨(), h⟩
    D := D.X
    B := B.X
    i := id
    embedding := IsEmbedding.id
    localClosed := by rw [range_id]; exact isClosed_univ.isLocallyClosed
    family := D.powerFamily B R W
    b := t
    fiber := ?_
    dim := ?_
    c := 0
    projection := ?_
    laws := D.power_laws B R W hR
    components := fun _ _ _ hY => D.bound_power_components B R W (D.joint B W) hY
    power := D.arithmeticPowerOfEstimates B hD hB R W e }⟩
  · rw [preimage_id_eq, image_id, id_eq, (D.closed_fibers B R hR t).closure_eq]
    exact B.image_inside _
  · intro Z _
    rw [he, PackedModels.dimB_coe]
  · intro Z _ Y _ hlt
    rw [he, he, hq, hq, sub_zero, sub_zero, PackedModels.aB_coe, PackedModels.aB_coe]
    have h := WeightedVariation.quotient_of_sublist (List.Sublist.refl [W])
    rw [WeightedVariation.sum_singleton] at h
    exact h.projectionRanks B.smooth hlt.le

end ModelObj
end ZilberPink.Coordinates
