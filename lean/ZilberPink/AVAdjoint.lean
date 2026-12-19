import ZilberPink.AVInvariant
import ZilberPink.RationalLieSpace

/-!
# The adjoint subvariation

In the reference marking the image of the integral lattice spans
the Lie algebra of the generic Mumford–Tate group. Both the group
and the monodromy preserve this subspace by conjugation.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ}

namespace EndHodge

def unpackEquiv (r : ℕ) : Vec (r*r) ≃ₗ[ℂ] Mat r where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def subspace (U : Submodule ℂ (Mat r)) : Submodule ℂ (Vec (r*r)) :=
  U.comap (unpackEquiv r).toLinearMap

@[simp] theorem mem_subspace {U : Submodule ℂ (Mat r)} {v : Vec (r*r)} :
    v ∈ subspace U ↔ unpack v ∈ U := Iff.rfl

noncomputable def lieSubspace {G : Set (Mat r)} (hG : RationalGroup G) : Submodule ℂ (Vec (r*r)) :=
  subspace (lieSpace hG)

@[simp] theorem pack_mem_lieSubspace {G : Set (Mat r)} (hG : RationalGroup G) {T : Mat r} :
    pack T ∈ lieSubspace hG ↔ T ∈ lie G := by
  rw [lieSubspace, mem_subspace, unpack_pack]
  rfl

end EndHodge

namespace Variation

open EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

theorem exists_matrixSubsystem (U : Submodule ℂ (Mat r))
    (hr : ∀ (σ : ℂ ≃+* ℂ) T, T ∈ U → T.map σ ∈ U)
    (hg : ∀ T ∈ V.genericGroup z, MapsTo (sandwich T T⁻¹) U U)
    (hm : ∀ e ∈ V.monodromyGroup z, MapsTo e.act U U) :
    ∃ (s : ℕ) (E : IntegralEmbedding (r*r) s),
      E.space = subspace U ∧ Nonempty ((V.based hs z).endomorphisms.Subsystem E) := by
  apply V.exists_endSubsystem hs z
  · exact fun σ v hv => hr σ (unpack v) hv
  · intro T ht v hv
    change unpack ((pair T T⁻¹).mulVec v) ∈ U
    rw [unpack_mulVec]
    exact hg T ht hv
  · intro e he v hv
    change unpack ((pair e.l (e.l)⁻¹).mulVec v) ∈ U
    rw [unpack_mulVec, Matrix.inv_eq_right_inv e.lv]
    exact hm e he hv

theorem exists_adjointSubsystem :
    ∃ (s : ℕ) (E : IntegralEmbedding (r*r) s), E.space = lieSubspace (V.rational_genericGroup hs z) ∧
      Nonempty ((V.based hs z).endomorphisms.Subsystem E) := by
  let hG := V.rational_genericGroup hs z
  apply V.exists_matrixSubsystem hs z (lieSpace hG)
  · exact fun σ _ h => hG.map_mem_lie σ h
  · intro T ht
    apply hG.sandwich_lie ht (hG.inv_mem ht)
    change T * 1 * T⁻¹ = 1
    rw [mul_one, T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hG.det_ne ht))]
  · exact fun e h => e.maps_lie (V.monodromy_maps_genericGroup z e h)

end Variation
end ZilberPink.Coordinates
