import ZilberPink.MLLieAdjoint
import ZilberPink.MLLieOrthogonal
import ZilberPink.NFMonodromy
import ZilberPink.MJCenter

/-!
# The normalizer of the algebraic monodromy Lie algebra

The Weil adjoint preserves the Lie algebra. Thus the orthogonal
complement in the endomorphisms, for the induced positive definite
form, is stable under brackets with the algebra. The component
of a normalizing matrix in this complement must commute with
the entire algebra.
-/

namespace ZilberPink.Coordinates

open EndHodge Matrix Set
open scoped ComplexOrder

variable {r : ℕ}

theorem normalizing_split_of_adjoint {J : Submodule ℂ (Mat r)} {W X : Mat r}
    (hw : W.PosDef) (hc : ∀ A ∈ J, ∀ B ∈ J, A * B - B * A ∈ J)
    (ha : ∀ A ∈ J, ∃ T ∈ J, A.conjTranspose * W = W * T)
    (hn : ∀ A ∈ J, X * A - A * X ∈ J) :
    ∃ B ∈ J, ∀ A ∈ J, Commute A (X - B) := by
  obtain ⟨E, he⟩ := ComplexEmbedding.exists_space (subspace J)
  let K := E.perpendicular (action W)
  have hcomp : IsCompl (subspace J) K := by
    simpa only [he] using E.isCompl_perpendicular (action_posDef hw)
  have hx : pack X ∈ subspace J ⊔ K := by rw [hcomp.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, heq⟩ := Submodule.mem_sup.mp hx
  let B := unpack u
  have hb : B ∈ J := hu
  have he' : X - B = unpack v := by
    have h : B + unpack v = X := (congrArg unpack heq).trans (unpack_pack X)
    rw [← h, add_sub_cancel_left]
  refine ⟨B, hb, fun A hA => ?_⟩
  have hk : MapsTo (ad A).mulVec K K := by
    obtain ⟨T, hT, heT⟩ := ha A hA
    apply E.mapsTo_perpendicular (ad_adjoint ((Matrix.isUnit_iff_isUnit_det _).mp hw.isUnit) heT)
      (action_posDef hw).isHermitian
    rw [he]
    intro w hw'
    change (ad T).mulVec w ∈ subspace J
    rw [← pack_unpack w, ad_mulVec_pack, mem_subspace, unpack_pack]
    exact hc T hT _ hw'
  let D := A * (X - B) - (X - B) * A
  have hD : D ∈ J := by
    have ht : D = (B * A - A * B) - (X * A - A * X) := by
      unfold D
      rw [mul_sub, sub_mul]
      abel
    rw [ht]
    exact J.sub_mem (hc B hb A hA) (hn A hA)
  have h₁ : pack D ∈ subspace J := by rwa [mem_subspace, unpack_pack]
  have h₂ : pack D ∈ K := by
    unfold D
    rw [← ad_mulVec_pack, he', pack_unpack]
    exact hk hv
  have hzero := Submodule.disjoint_def.mp hcomp.disjoint _ h₁ h₂
  exact sub_eq_zero.mp ((unpackEquiv r).symm.injective (hzero.trans (map_zero _).symm))

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X)

include hs in
/-- Inside any space containing the monodromy Lie algebra, the
normalizing directions are sums of monodromy and commuting directions. -/
theorem mem_monodromy_sup_centralizer {L : Submodule ℂ (Mat r)}
    (hl : lieSpace (V.rational_algebraicMonodromy z) ≤ L) {A : Mat r} (hA : A ∈ L)
    (hn : ∀ T ∈ lieSpace (V.rational_algebraicMonodromy z),
      A * T - T * A ∈ lieSpace (V.rational_algebraicMonodromy z)) :
    A ∈ lieSpace (V.rational_algebraicMonodromy z) ⊔ (L ⊓ V.monodromyCentralizer z) := by
  let G := V.rational_algebraicMonodromy z
  have hd := V.normalMonodromy_smooth hs z
  obtain ⟨B, hB, h⟩ := normalizing_split_of_adjoint (J := lieSpace G)
    (weil_posDef (V.polarized z z (V.covers z)))
    (fun _ hx _ hy => G.derivedSpan_le (bracket_mem_derivedSpan hx hy))
    (fun _ hx => V.exists_lie_monodromy_adjoint hd hx) hn
  exact Submodule.mem_sup.mpr ⟨B, hB, A - B, ⟨L.sub_mem hA (hl hB), h⟩, add_sub_cancel B A⟩

end Variation
end ZilberPink.Coordinates
