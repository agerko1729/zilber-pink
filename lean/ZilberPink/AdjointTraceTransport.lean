import ZilberPink.AdjointTraceAction
import ZilberPink.TannakianVariation
import ZilberPink.DyadicLieUnits
import ZilberPink.MOSplit

/-!
# The two completed geometric representations satisfy the same conjugation equations
-/

namespace ZilberPink.Coordinates.Variation

open Arithmetic Trace Set
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X}

theorem dyadicPi_mem_complex (f : ℚ_[2] →+* ℂ) (g : M.LoopCompletion z) :
    (V.dyadicPi z g).map f ∈ V.algebraicMonodromy z := by
  apply (PadicLie.points_iff (V.rational_algebraicMonodromy z) f _).mp
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp ((Group.isUnit g).map (V.dyadicPi z))).ne_zero,fun p hp => ?_⟩
  let t := fun g : M.LoopCompletion z => DyadicOrbit.MatrixRows.coordinates (V.dyadicPi z g)
  have ht : Continuous t := continuous_pi fun ij => (dyadic_continuous _).matrix_elem ij.1 ij.2
  have he : Continuous (fun g => MvPolynomial.eval₂ (algebraMap ℚ ℚ_[2]) (t g) p) := by
    simp only [← MvPolynomial.eval_map]
    exact (MvPolynomial.continuous_eval _).comp ht
  refine completed_ext he (continuous_const (y := (0 : ℚ_[2]))) ?_ g
  intro u
  have hA : (V.integerPiMatrices z u).map (Int.castRingHom ℂ) ∈ V.algebraicMonodromy z := by
    rw [V.integerPiMatrices_cast]
    exact V.piMatrices_mem_algebraicMonodromy _
  have hm : (V.integerPiMatrices z u).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Group.isUnit u).map (V.integerPiMatrices z))).ne_zero
  change MvPolynomial.eval₂ _ (DyadicOrbit.MatrixRows.coordinates (dyadic _ (eta _ u))) p = 0
  rw [dyadic_eta]
  exact (RationalLocus.cast_mem ℚ_[2] _ hA hm).2 p hp

namespace MonodromySplit

variable {V} [IrreducibleSpace X] {hs : M.Smooth} (D : V.MonodromySplit hs z)

theorem acts_piMatrices (g : M.Loops z) :
    D.E.Acts (V.piMatrices (M.point z) g) (D.moving.variation.piMatrices (M.point z) g) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  intro v
  have he := D.moving.end_transport γ v
  rw [V.based_loop] at he
  change (V.transportChange γ).l * EndHodge.unpack (D.E.A.mulVec v) =
    EndHodge.unpack (D.E.A.mulVec ((D.moving.variation.transportChange γ).l.mulVec v)) * (V.transportChange γ).l
  rw [he,RationalChange.act,mul_assoc,(V.transportChange γ).vl,mul_one]

theorem acts_dyadicPi (g : M.LoopCompletion z) :
    D.E.Acts (V.dyadicPi z g) (D.moving.variation.dyadicPi z g) := by
  let W := D.moving.variation
  refine (D.E.acts_iff _ _).mpr fun i => ?_
  have hc : Continuous (fun g => D.E.actsTest (V.dyadicPi z g) (W.dyadicPi z g) i) := by
    have hv : Continuous (V.dyadicPi z) := dyadic_continuous _
    have hw : Continuous (W.dyadicPi z) := dyadic_continuous _
    unfold IntegralEmbedding.actsTest
    refine (hv.mul continuous_const).sub ((continuous_matrix fun a b => ?_).mul hv)
    change Continuous (fun g => ∑ k, (D.E.entry (Segre.index a b) k : ℚ_[2]) * W.dyadicPi z g k i)
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (hw.matrix_elem k i)
  refine completed_ext hc (continuous_const (y := (0 : Square ℚ_[2] r))) ?_ g
  intro u
  have he := (D.E.acts_iff _ _).mp (D.acts_piMatrices u) i
  rw [← V.integerPiMatrices_cast,← D.moving.variation.integerPiMatrices_cast,D.E.actsTest_map] at he
  have hi : D.E.actsTest (V.integerPiMatrices z u) (W.integerPiMatrices z u) i = 0 :=
    Matrix.ext fun a b => Int.cast_injective (α := ℂ) (by
      simpa only [Matrix.zero_apply,Int.cast_zero] using congrFun (congrFun he a) b)
  simp only [dyadicPi,dyadic_eta,D.E.actsTest_map,hi,Matrix.map_zero _ (Int.castRingHom ℚ_[2]).map_zero]

end MonodromySplit
end
end ZilberPink.Coordinates.Variation
