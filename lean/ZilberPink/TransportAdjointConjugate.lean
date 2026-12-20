import ZilberPink.TransportAdjointFull

/-!
# Complex comparison of adjoint loop matrices

A fixed complex change of coordinates is allowed. Only
loops of a finite-index subgroup of the first fundamental
group need to occur on the second base.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {V : Variation M r}
    {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
    {W : Variation N D.s} (ht : N.Smooth) (b : T) (hw : W.weight = 0) {A : Mat D.s} (hA : A.det ≠ 0)
include hw hA

theorem fullMonodromyLie_of_conjugate_adjoint
    (hm : ∀ x, A * D.E.adjointMap ℂ x * A⁻¹ ∈ lie (W.algebraicMonodromy b)) : W.FullMonodromyLie ht b := by
  let ad := (sandwich A A⁻¹).comp ((D.E.adjointMap ℂ).comp A⁻¹.mulVecLin)
  apply W.fullMonodromyLie_of_adjoint ht b hw ad
  · have hu := isUnit_iff_ne_zero.mpr hA
    have he (x : Vec D.s) : A⁻¹ * ad x * A = D.E.adjointMap ℂ (A⁻¹.mulVec x) := by
      change A⁻¹ * (A * D.E.adjointMap ℂ (A⁻¹.mulVec x) * A⁻¹) * A = _
      rw [← mul_assoc,← mul_assoc,A.nonsing_inv_mul hu,one_mul,mul_assoc,A.nonsing_inv_mul hu,mul_one]
    intro x y h
    have hh := D.adjointMap_injective ℂ ((he x).symm.trans ((congrArg (fun Z => A⁻¹ * Z * A) h).trans (he y)))
    simpa only [Matrix.mulVec_mulVec,A.mul_nonsing_inv hu,Matrix.one_mulVec] using congrArg A.mulVec hh
  · intro x y
    change (A * D.E.adjointMap ℂ (A⁻¹.mulVec x) * A⁻¹).mulVec y =
      -(A * D.E.adjointMap ℂ (A⁻¹.mulVec y) * A⁻¹).mulVec x
    simp only [← Matrix.mulVec_mulVec]
    rw [D.adjoint_antisymmetric,Matrix.mulVec_neg]
  exact fun x => hm _

theorem fullMonodromyLie_of_conjugate_loops (L : Subgroup (FundamentalGroup M.Points (M.point z))) [L.FiniteIndex]
    (hm : ∀ a ∈ L, A * (D.moving.variation.loopChange z a).l * A⁻¹ ∈ W.algebraicMonodromy b) :
    W.FullMonodromyLie ht b := by
  let U := D.moving.variation
  let H := L.map (U.loopChange z)
  have hh : H ≤ U.monodromyGroup z := by
    rw [← U.loopChange_top z]
    exact Subgroup.map_mono le_top
  have he : lie (matrixClosure H) = lie (U.algebraicMonodromy z) := lie_matrixClosure_eq hh (U.index_loopChange z L)
  have h₁ : sandwich A A⁻¹ 1 = 1 := by
    change A * 1 * A⁻¹ = 1
    rw [mul_one,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA)]
  have h : MapsTo (sandwich A A⁻¹) (matrixClosure H) (W.algebraicMonodromy b) := by
    apply (W.rational_algebraicMonodromy b).mapsTo_frameClosure
    · intro i j
      exact FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
        (FrameRegular.const (A i l)).mul (FrameRegular.entry l k)).mul (FrameRegular.const (A⁻¹ k j))
    · rintro _ ⟨e,_,rfl⟩
      exact e.det_left_ne_zero
    · intro R hR
      change (A * R * A⁻¹).det ≠ 0
      rw [Matrix.det_mul,Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hA hR.1) (isUnit_iff_ne_zero.mp (A.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hA)))
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact hm a ha
  have hl := sandwich_lie_of_mapsTo h h₁
  rw [he] at hl
  exact D.fullMonodromyLie_of_conjugate_adjoint ht b hw hA (fun x => hl (D.adjointMap_mem_monodromyLie x))

end
end ZilberPink.Coordinates.Variation.MonodromySplit
