import ZilberPink.ABATorus
import ZilberPink.AADFinite

/-!
# Full monodromy and the defect of a subvariety

For two variations of common weight with full monodromy Lie
algebras, equality of the trace characters determines all
orbit dimensions and defects, without taking external powers.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {W : Variation M s} {hs : M.Smooth} {z : X}

theorem FullMonodromyLie.moving_orbit (h : V.FullMonodromyLie hs z) (D : V.MonodromySplit hs z) :
    D.moving.variation.data.a = V.data.a := by
  apply funext
  apply V.orbit_of_contains_derived hs z D.moving
  rw [D.monodromy]
  change EndHodge.subspace (derivedSpan (V.genericGroup z)) ≤
    EndHodge.subspace (lieSpace (V.rational_algebraicMonodromy z))
  rw [show lieSpace (V.rational_algebraicMonodromy z) = lieSpace (V.rational_genericGroup hs z) from h]
  exact fun _ ht => (V.rational_genericGroup hs z).derivedSpan_le ht

theorem LoopMap.orbit_le_of_full {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F)
    (hw : V.weight = W.weight) (hW : W.FullMonodromyLie hs z) (Y : Subvariety X) :
    W.data.a Y ≤ V.data.a Y := by
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth hs z
  rw [← hW.moving_orbit D]
  exact (h.moving_representation hw D).orbit_le Y

theorem EqualLoopTraces.orbit_eq_of_full (h : V.EqualLoopTraces W) (hw : V.weight = W.weight)
    (hV : V.FullMonodromyLie hs z) (hW : W.FullMonodromyLie hs z) : V.data.a = W.data.a := by
  obtain ⟨F,hF⟩ := V.exists_loopMap_of_trace W z hs (h z)
  obtain ⟨G,hG⟩ := W.exists_loopMap_of_trace V z hs (h.symm z)
  exact funext fun Y => le_antisymm (hG.orbit_le_of_full hw.symm hV Y) (hF.orbit_le_of_full hw hW Y)

theorem EqualLoopTraces.defect_eq_of_full (h : V.EqualLoopTraces W) (hw : V.weight = W.weight)
    (hV : V.FullMonodromyLie hs z) (hW : W.FullMonodromyLie hs z) : V.data.e = W.data.e :=
  funext fun Y => congrArg (· - sdim Y) (congrFun (h.orbit_eq_of_full hw hV hW) Y)

end Variation

/-- The finite representatives are chosen inside the prescribed class.
No stability of the base or condition on the input subvarieties is needed. -/
theorem ModelObj.finite_defect_representatives (B : ModelObj) {r : ℕ} {w : ℤ}
    (A : Set (Variation B.M r))
    (hw : ∀ V ∈ A, V.weight = w) (hf : ∀ V ∈ A, ∃ z, V.FullMonodromyLie B.smooth z) :
    ∃ L : Finset (Variation B.M r), (↑L : Set (Variation B.M r)) ⊆ A ∧
      ∀ V ∈ A, ∃ W ∈ L, V.data.e = W.data.e := by
  let z := Classical.arbitrary B.X
  let x := B.M.point z
  let e := Homeomorph.refl B.M.Points
  obtain ⟨S,hS,hg⟩ := B.M.finite_alphabet B.smooth x
  obtain ⟨L,hL,he⟩ := TraceBound.finite_representatives B.smooth e x r hS hg A
  refine ⟨L,hL,fun V hV => ?_⟩
  obtain ⟨W,hW,ht⟩ := he V hV
  obtain ⟨u,hu⟩ := hf V hV
  obtain ⟨v,hv⟩ := hf W (hL hW)
  exact ⟨W,hW,(V.equalLoopTraces_of_pointed W e x ht).defect_eq_of_full
    ((hw V hV).trans (hw W (hL hW)).symm) hu (hv.at_point u)⟩

end
end ZilberPink.Coordinates
