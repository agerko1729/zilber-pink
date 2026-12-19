import ZilberPink.ACNOrbit
import ZilberPink.ACGMark
import ZilberPink.MOIntegral

/-!
# Geometric containment at principal level

On a smooth irreducible base this applies to any based
loop at level three or four. On a subvariety it applies
to loops along which that subvariety is locally parametrized,
based at a point of maximal group dimension.
-/

namespace ZilberPink.Coordinates

noncomputable section

open PrincipalLevel
variable {r : ℕ}

open Set Tensor

theorem Tensor.LineDetector.fixed_of_principal {G : Set (Mat r)} (D : LineDetector G)
    {e : RationalChange r} {n : ℕ} (he : e.l ∈ G) (hi : e.integral)
    (hn : n = 3 ∨ n = 4) (hp : e.Principal n) : (rho D.m D.k e.l).mulVec D.v = D.v := by
  rcases D.sign hi he with h|h
  · exact h
  refine hp.fixed_tensor hn (by decide : 0 < 2) ?_
  rw [pow_two,RationalChange.mul_l,rho_mul,← Matrix.mulVec_mulVec,h,Matrix.mulVec_neg,h,neg_neg]

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {Z : Subvariety X} {d : ℕ} {e : RationalChange r}

theorem principal_monodromy (hs : M.Smooth) (he : e ∈ V.monodromyGroup z)
    (hd : d = 3 ∨ d = 4) (hp : e.Principal d) : e.l ∈ V.genericGroup z := by
  obtain ⟨γ,rfl⟩ := he
  exact (V.rational_genericGroup hs z).mem_of_principal (V.polarized z z (V.covers z))
    (V.torus_subset_genericGroup z) (V.transportChange_integral γ) (V.transportChange_isometry γ)
    (V.transport_maps_genericGroup γ) hd hp

theorem principal_loop_along {γ : Path (M.point z) (M.point z)}
    (hγ : ParametrizedAlong Z γ) (hm : V.dimPointLie z = V.data.g Z)
    (hd : d = 3 ∨ d = 4) (hp : (V.transportChange γ).Principal d) :
    (V.transportChange γ).l ∈ V.markedGroup z z := by
  have hB := V.polarized z z (V.covers z)
  exact (rational_pointGroup V.weight V.label _ hB.basis).mem_of_principal hB (torus_le_pointGroup _ _ _)
    (V.transportChange_integral γ) (V.transportChange_isometry γ)
    (fun _ h => V.group_inclusion_along hγ hm ⟨_,h,rfl⟩) hd hp

namespace GenericMark

variable {V} (s : V.GenericMark z Z)

theorem group_image : s.e.act '' V.markedGroup s.x s.x = s.group :=
  s.e.pointGroup_eq fun _ => (columnSpace_mul _ _ _).symm

theorem principal_along {γ : Path (M.point s.x) (M.point s.x)} (hγ : ParametrizedAlong Z γ)
    (hd : d = 3 ∨ d = 4) (hp : (V.transportChange γ).Principal d) :
    s.e.act (V.transportChange γ).l ∈ s.group := by
  rw [← s.group_image]
  exact ⟨_,V.principal_loop_along hγ s.generic hd hp,rfl⟩

theorem fixed_hodge_line {G : Set (Mat r)} (D : LineDetector G) (hh : D.IsHodge V.weight V.label s.frame)
    (he : e.l ∈ s.group) (hi : e.integral) (hd : d = 3 ∨ d = 4) (hp : e.Principal d) :
    (rho D.m D.k e.l).mulVec D.v = D.v :=
  D.fixed_of_principal ((D.isHodge_iff s.polarized).mp hh he) hi hd hp

end GenericMark
end Variation

end

end ZilberPink.Coordinates
