import ZilberPink.JointDominanceAction
import ZilberPink.JointDominanceCombine

/-!
# Restricting a moving loop realization to an ideal

A realization of the original moving system also
compares the moving system of either summand.
-/

namespace ZilberPink.Coordinates.Variation

open Function Set
noncomputable section

variable {A : ModelObj} {r s t : ℕ} {V : Variation A.M r} {W : Variation A.M s} {z : A.X}

theorem LoopInclusion.symm_of_rank (h : V.LoopInclusion W z) (he : r = s) : W.LoopInclusion V z := by
  subst s
  obtain ⟨X,hi,hX⟩ := h
  have hd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  have hl := X.nonsing_inv_mul hd
  have hr := X.mul_nonsing_inv hd
  refine ⟨X⁻¹,fun _ _ h => ?_,fun g => ?_⟩
  · simpa only [Matrix.mulVec_mulVec,hr,Matrix.one_mulVec] using congrArg X.mulVec h
  have ht := congrArg (fun Y => X⁻¹ * Y * X⁻¹) (hX g).symm
  dsimp only at ht
  rw [← mul_assoc X⁻¹ X,hl,one_mul,mul_assoc X⁻¹,mul_assoc _ X X⁻¹,hr,mul_one] at ht
  exact ht

variable {T : IntegralEmbedding (r*r) s} {U : IntegralEmbedding (r*r) t}
    (P : (V.based A.smooth z).endomorphisms.Subsystem T) (Q : (V.based A.smooth z).endomorphisms.Subsystem U)

theorem Subsystem.loopInclusion_of_le (h : T.space ≤ U.space) : Q.variation.LoopInclusion P.variation z := by
  let X := U.L * T.A
  have he (v : Vec s) : U.basisMap (X.mulVec v) = T.basisMap v := by
    simp only [IntegralEmbedding.basisMap_apply,X,← Matrix.mulVec_mulVec,U.project (h (T.mem_space v))]
  refine ⟨X,fun u v hx => T.basisMap_injective ((he u).symm.trans ((congrArg U.basisMap hx).trans (he v))),
    fun g => Matrix.ext_iff_mulVec.mpr fun v => U.basisMap_injective ?_⟩
  rw [← Matrix.mulVec_mulVec,Q.basis_pi,he,← Matrix.mulVec_mulVec,he,P.basis_pi]

variable (h : T.space ⊔ U.space = V.monodromySpace z) (hd : Disjoint T.space U.space)

include P Q h hd in
theorem Subsystem.realization_restrict (R : V.MovingLoopRealization A.smooth) :
    Nonempty (P.variation.MovingLoopRealization A.smooth) := by
  let x := R.f R.z
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨D⟩ := P.variation.exists_monodromySplit_smooth A.smooth z
  obtain ⟨N⟩ := P.variation.exists_monodromySplit_smooth A.smooth x
  have hm := P.loopInclusion_of_le M.moving (le_sup_left.trans (h.le.trans M.monodromy.ge))
  have hr : D.s = s := D.rank_eq.trans (P.monodromyDimension_of_split Q h hd)
  have ht := (P.loopInclusion_of_split Q h hd D).symm_of_rank hr
  have hu := (((M.loopInclusion_change R.D).trans (hm.trans ht)).change_point x).trans (N.loopInclusion_change D)
  obtain ⟨F,hF⟩ := (hu.pullback R.map R.z).loopMap
  exact ⟨⟨R.C,R.f,R.map,R.covering,R.onto,R.fibers,R.z,N,R.B,R.stable,R.W,R.j,R.regular,
    F.comp R.compare,R.loops.trans hF⟩⟩

end
end ZilberPink.Coordinates.Variation
