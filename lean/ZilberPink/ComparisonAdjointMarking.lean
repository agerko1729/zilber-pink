import ZilberPink.MAInvariant

/-!
# The generic group in the based markings

The selected path to the reference point has trivial transport
in the changed lattice. Thus the matrices describing the
generic group are independent of the patch.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z x : X)

theorem based_genericGroup_at : (V.based hs z).genericGroup x = V.genericGroup z := by
  let W := V.based hs z
  obtain ⟨γ,hγ⟩ := V.exists_referenceTransport z x
  have he : W.transportChange γ = 1 := by
    have ht := (V.originalLattice z).transportChange hs γ
    change W.transportChange γ = (1 * V.referenceTransport z z) * V.transportChange γ *
      (1 * V.referenceTransport z x)⁻¹ at ht
    simpa [hγ] using ht
  have hv := W.transport_maps_genericGroup γ
  have hw := W.transport_maps_genericGroup γ.symm
  have hi : (1 : RationalChange r).act = id := by
    funext T
    change 1 * T * 1 = T
    rw [one_mul,mul_one]
  rw [he,hi] at hv
  rw [W.transportChange_symm,he,inv_one,hi] at hw
  exact (Set.Subset.antisymm hv hw).trans (V.based_genericGroup hs z)

end ZilberPink.Coordinates.Variation
