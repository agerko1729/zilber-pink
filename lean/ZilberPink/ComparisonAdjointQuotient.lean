import ZilberPink.ComparisonAdjointMarking
import ZilberPink.ComparisonAdjointDerivative
import ZilberPink.ComparisonTensorLattice
import ZilberPink.PointRealizationQuotient
import ZilberPink.MIProjection

/-!
# Linear quotients of the generic adjoint systems

Differentiate the local map on the two generic groups.
In the based markings their Lie spaces are constant.
Restriction gives a rational surjection compatible with
the local tori of the two adjoint systems.
-/

namespace ZilberPink.Coordinates

open Set EndHodge
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {r s : ℕ} {G : Set (Mat r)} {φ : Mat r → Mat s}

theorem RegularHom.conjugate_derivative (h : RegularHom G φ) (hG : RationalGroup G) {T : Mat r} (hT : T ∈ G)
    {A : Mat r} (hA : A ∈ lie G) :
    T * A * T⁻¹ ∈ lie G ∧ fderiv ℂ φ 1 (T * A * T⁻¹) = φ T * fderiv ℂ φ 1 A * (φ T)⁻¹ := by
  have hi := hG.inv_mem hT
  have he : T * T⁻¹ = 1 := T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hG.det_ne hT))
  have hu : sandwich T T⁻¹ 1 = 1 := by change T * 1 * T⁻¹ = 1; rw [mul_one,he]
  refine ⟨hG.sandwich_lie hT hi hu hA,?_⟩
  have hv : φ T * φ T⁻¹ = 1 := by rw [← h.mul _ hT _ hi,he,h.one]
  rw [Matrix.inv_eq_right_inv hv]
  exact h.derivative_sandwich hG hT hi hu hA

namespace Variation.LocalHodgeRepresentation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k l : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {hs : M.Smooth} {z : X}
    {E : IntegralEmbedding (r*r) k} {F : IntegralEmbedding (s*s) l}

theorem generic_quotient (h : V.LocalHodgeRepresentation W)
    (A : (V.based hs z).endomorphisms.Subsystem E) (B : (W.based hs z).endomorphisms.Subsystem F)
    (ha : E.space = lieSubspace (V.rational_genericGroup hs z))
    (hb : F.space = lieSubspace (W.rational_genericGroup hs z)) :
    A.variation.LocalHodgeQuotient B.variation := by
  let C := V.based hs z
  let D := W.based hs z
  have hh : C.LocalHodgeRepresentation D :=
    (((V.originalLattice z).localQuotients hs).2.representation.trans h).trans (W.quotient_based hs z).representation
  refine ⟨rfl,fun x => ?_⟩
  obtain ⟨f,hf,hr,_,he⟩ := hh.generic_surjection hs x
  let H := V.rational_genericGroup hs z
  let J := lieSpace H
  have hc : C.genericGroup x = V.genericGroup z := V.based_genericGroup_at hs z x
  have hd : D.genericGroup x = W.genericGroup z := W.based_genericGroup_at hs z x
  have he' : J.map (fderiv ℂ f 1).toLinearMap = lieSpace (W.rational_genericGroup hs z) := by
    simpa only [hc,hd] using he
  rw [hc] at hr
  obtain ⟨P,hP⟩ := E.exists_adjoint_quotient F (J:=J) ha (fderiv ℂ f 1).toLinearMap
    (fun σ _ hX => hr.derivative_map H σ hX) (by rw [he']; exact hb)
  refine ⟨x,x,P,hf.mono fun y hy => ?_⟩
  refine ⟨hy.1,hy.2.1,fun t ht => ?_⟩
  let T := torusOperator C.weight C.label (C.H x y) t
  have ht' : T ∈ V.genericGroup z := V.based_torus_mem hs z hy.1 ht
  have hk := hP T (f T) (fun _ hu => hr.conjugate_derivative H ht' hu)
  unfold T at hk
  rw [hy.2.2.2 t ht,A.Ad_torus hy.1 ht,B.Ad_torus hy.2.1 ht] at hk
  exact hk

end Variation.LocalHodgeRepresentation
end
end ZilberPink.Coordinates
