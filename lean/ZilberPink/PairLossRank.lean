import ZilberPink.PairDropList

/-!
# Orbit increments for three systems

The two derived ideals describing independent motions in
the first block are stable under the negative adjoint
weight projection. Their filtered ranks obey the usual
dimension formula for a sum and an intersection.
-/

namespace ZilberPink.Coordinates.PairLoss

open Set PairGain WeightedVariation HodgeSum
noncomputable section

private theorem modular_rank {r : ℕ} (P Q F : Submodule ℂ (Mat r)) (L : Mat r →ₗ[ℂ] Mat r)
    (hk : ∀ T, L T = 0 ↔ T ∈ F) (hi : ∀ T, L (L T) = L T)
    (hp : MapsTo L P P) (hq : MapsTo L Q Q) :
    Filtered.rank F (P ⊓ Q) + Filtered.rank F (P ⊔ Q) = Filtered.rank F P + Filtered.rank F Q := by
  have hm (A) : A - L A ∈ F := (hk _).mp (by rw [map_sub,hi,sub_self])
  have he : (P ⊔ Q) ⊓ F = (P ⊓ F) ⊔ (Q ⊓ F) := by
    refine le_antisymm ?_ (sup_le (inf_le_inf_right F le_sup_left) (inf_le_inf_right F le_sup_right))
    rintro X ⟨hx,hf⟩
    obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp hx
    have hz := (hk _).mpr hf
    rw [map_add] at hz
    refine Submodule.mem_sup.mpr ⟨A - L A,⟨P.sub_mem hA (hp hA),hm A⟩,
      B - L B,⟨Q.sub_mem hB (hq hB),hm B⟩,?_⟩
    rw [sub_add_sub_comm,hz,sub_zero]
  have hg : (P ⊓ F) ⊓ (Q ⊓ F) = (P ⊓ Q) ⊓ F := by rw [inf_inf_inf_comm,inf_idem]
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ F) (Q ⊓ F)
  rw [← he,hg] at h₂
  unfold Filtered.rank
  omega

variable {B : ModelObj} {w : ℤ} (U V T : WeightedVariation B.M w) (x : B.X)

private theorem stable {z : ℂ} (hz : z ≠ 0) :
    MapsTo (adjointAction U.V.weight U.V.label (U.V.H x x) z) (restriction U V x) (restriction U V x) := by
  have hb := (U.V.polarized x x (U.V.covers x)).basis
  have hG := U.V.markedGroup_rational (U.V.covers x)
  have ht := torus_le_pointGroup U.V.weight U.V.label (U.V.H x x)
  rintro A ⟨hA,hL⟩
  constructor
  · apply maps_derivedSpan_of_maps_lie _ _ hA
    · have he := adjoint_one U.V.weight U.V.label (U.V.H x x) (isUnit_iff_ne_zero.mpr hb) (inv_ne_zero hz)
      simpa only [adjointAction,sandwich,LinearMap.coe_mk,AddHom.coe_mk,inv_inv,mul_one] using he
    exact hG.sandwich_lie (ht (torusOperator_mem _ _ _ hb hz))
      (ht (torusOperator_mem _ _ _ hb (inv_ne_zero hz))) (adjoint_one _ _ _ (isUnit_iff_ne_zero.mpr hb) hz)
  obtain ⟨R,hR,rfl⟩ := hL
  have hk := (right_chart U V x).fixedProjection (U.weight.trans V.weight.symm) rfl
  obtain ⟨_,_,_,_,hh⟩ := hk
  refine ⟨_,hh z hz R hR,?_⟩
  exact (left_chart U V x).2.2.l_adjointAction ((left_chart U V x).2.2.respects_lie
    ((U.plus V).V.polarized _ _ ((U.plus V).V.covers x)).basis hR.1) hz

private theorem stable_negative (W : Weights U.V.label) :
    MapsTo (negative U.V.weight (U.V.H x x) W) (restriction U V x) (restriction U V x) := by
  intro A hA
  rw [negative_apply]
  exact (restriction U V x).sum_mem fun i _ => (restriction U V x).smul_mem _ (stable U V x (W.valid i) hA)

theorem point_identity :
    (U.plus (V.plus T)).V.pointOrbitRank x - (V.plus T).V.pointOrbitRank x +
        Filtered.rank (parabolicSpace U.V.label (U.V.H x x)) (restriction U V x ⊔ restriction U T x) =
      ((U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x) +
        ((U.plus T).V.pointOrbitRank x - T.V.pointOrbitRank x) := by
  rw [rank_restriction,rank_restriction,rank_restriction,restriction_plus]
  obtain ⟨W⟩ := exists_weights U.V.label
  have hd := isUnit_iff_ne_zero.mpr (U.V.polarized x x (U.V.covers x)).basis
  exact modular_rank _ _ _ _ (negative_zero _ _ W hd) (negative_idempotent _ _ W hd)
    (stable_negative U V x W) (stable_negative U T x W)

end
end ZilberPink.Coordinates.PairLoss
