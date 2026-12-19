import ZilberPink.MONormal
import ZilberPink.MAFiniteCriterion

/-!
# A disjoint subsystem centralizes algebraic monodromy

The bracket lies in the subsystem by path invariance and
in the monodromy Lie algebra by normalization. Disjointness
forces it to vanish, so the action on the subsystem is finite.
-/

namespace ZilberPink.Coordinates

open Set EndHodge

variable {r s : ℕ}

namespace EndHodge

noncomputable def matrixSpace (U : Submodule ℂ (Vec (r * r))) : Submodule ℂ (Mat r) :=
  U.comap (unpackEquiv r).symm.toLinearMap

@[simp] theorem mem_matrixSpace (U : Submodule ℂ (Vec (r * r))) (T : Mat r) :
    T ∈ matrixSpace U ↔ pack T ∈ U := Iff.rfl

@[simp] theorem subspace_matrixSpace (U : Submodule ℂ (Vec (r * r))) :
    subspace (matrixSpace U) = U := by
  ext v
  rw [mem_subspace, mem_matrixSpace, pack_unpack]

end EndHodge

namespace Variation.Subsystem

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    {E : IntegralEmbedding (r * r) s} (D : (V.based hs z).endomorphisms.Subsystem E)

include D in
theorem commute_of_disjoint (h : V.NormalMonodromy z)
    (hG : E.space ≤ lieSubspace (V.rational_genericGroup hs z))
    (hd : Disjoint (V.monodromySpace z) E.space) {A T : Mat r}
    (ha : A ∈ lie (V.algebraicMonodromy z)) (ht : pack T ∈ E.space) : Commute A T := by
  have ht' := (pack_mem_lieSubspace _).mp (hG ht)
  have hr := V.monodromy_bracket_mem z h ht' ha
  have hh : pack (A * T - T * A) ∈ V.monodromySpace z := by
    apply (pack_mem_lieSubspace _).mpr
    rw [← neg_sub]
    exact (lieSpace (V.rational_algebraicMonodromy z)).neg_mem hr
  have hu := D.based_monodromy_bracket_mem (subspace_matrixSpace E.space).symm ha ht
  have he := Submodule.disjoint_def.mp hd _ hh hu
  exact sub_eq_zero.mp ((unpackEquiv r).symm.injective (he.trans (map_zero (unpackEquiv r).symm).symm))

theorem period_zero_of_disjoint (h : M.FixedPart) (hG : E.space ≤ lieSubspace (V.rational_genericGroup hs z))
    (hd : Disjoint (V.monodromySpace z) E.space) : D.variation.data.p (whole X) = 0 := by
  apply h.finite D.variation rfl (z := z)
  apply (D.based_finite_monodromy_iff_commute (subspace_matrixSpace E.space).symm).mpr
  exact fun _ ha _ ht => D.commute_of_disjoint (V.normalMonodromy_of_fixedPart z h) hG hd ha ht

end Variation.Subsystem
end ZilberPink.Coordinates
