import ZilberPink.ADAKernel
import ZilberPink.ComparableEndsPositive

/-! # A split integral projection modulo common annihilators -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix Set WeightDescent

noncomputable section

variable {k r : ℕ} {I : Type} {N : Fin k → Mat r} {v : I → Vec r}

def tupleMap (N : Fin k → Mat r) (v : I → Vec r) : Vec k →ₗ[ℂ] (I → Vec r) :=
  LinearMap.pi fun i => direction N (v i)

structure OffsetProjection (N : Fin k → Mat r) (v : I → Vec r) where
  entry : Matrix (Fin k) (Fin k) ℤ
  J : Vec k →L[ℂ] Vec k
  formula : ∀ z, J z = (entry.map (Int.castRingHom ℂ)).mulVec z
  keep : ∀ z, tupleMap N v (J z) = tupleMap N v z
  kill : ∀ z, tupleMap N v z = 0 → J z = 0

theorem Logs.exists_offsetProjection (hn : Logs N) (hv : ∀ i, Integral (v i)) : Nonempty (OffsetProjection N v) := by
  let U := (tupleMap N v).ker
  have hu (σ : ℂ ≃+* ℂ) (z : Vec k) (hz : z ∈ U) : σ ∘ z ∈ U := by
    exact funext fun i => hn.rational_kernel (hv i) σ z (congrFun hz i)
  obtain ⟨d,A,L,hL,hA⟩ := exists_integral_embedding U hu
  let a := A.map (Int.castRingHom ℂ)
  let b := L.map (Int.castRingHom ℂ)
  let M := 1 - A*L
  let J := (M.map (Int.castRingHom ℂ)).mulVecLin.toContinuousLinearMap
  have ha : b*a = 1 := by
    rw [show b*a = (L*A).map (Int.castRingHom ℂ) from (Matrix.map_mul ..).symm,hL]
    simp
  have hc (z) : J z = z - a.mulVec (b.mulVec z) := by
    change ((Int.castRingHom ℂ).mapMatrix (1-A*L)).mulVec z = _
    rw [map_sub,map_one,RingHom.mapMatrix_apply,Matrix.map_mul,sub_mulVec,one_mulVec,← mulVec_mulVec]
  refine ⟨⟨M,J,fun _ => rfl,?_,?_⟩⟩
  · intro z
    have hz : a.mulVec (b.mulVec z) ∈ U := hA ▸ (LinearMap.mem_range_self a.mulVecLin _)
    rw [hc,map_sub,LinearMap.mem_ker.mp hz,sub_zero]
  intro z hz
  have hz' : z ∈ U := hz
  obtain ⟨x,hx⟩ := hA.symm ▸ hz'
  change a.mulVec x = z at hx
  rw [hc,← hx,mulVec_mulVec _ b,ha,one_mulVec,sub_self]

namespace OffsetProjection

variable (P : OffsetProjection N v)

theorem idempotent (z : Vec k) : P.J (P.J z) = P.J z := by
  have h := P.kill (P.J z-z) (by rw [map_sub,P.keep,sub_self])
  rwa [map_sub,sub_eq_zero] at h

theorem action_eq (hn : Logs N) (z : Vec k) (i : I) :
    (action N (P.J z)).mulVec (v i) = (action N z).mulVec (v i) := by
  have he : (generator N (z-P.J z)).mulVec (v i) = 0 := by
    change tupleMap N v (z-P.J z) i = 0
    rw [map_sub,P.keep,sub_self,Pi.zero_apply]
  have hh : (action N (z-P.J z)).mulVec (v i) = v i := by
    simpa [HodgeMinors.phase,action] using WeightEstimate.kernel_fixed (nilpotent_generator hn.commute hn.nilp _) he 1
  conv_rhs => rw [show z = P.J z+(z-P.J z) by abel,action_add hn.commute,← mulVec_mulVec,hh]

theorem bounded [Fintype I] (C : ℝ) :
    ∃ K : ℝ, ∀ z, (∀ i, ∃ c, ‖c‖ ≤ C ∧ direction N (v i) (z-c) = 0) → ‖P.J z‖ ≤ K := by
  let A := tupleMap N v
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := (P.J.toLinearMap.comp g).exists_extend
  have he (x : Vec k) : L (A x) = P.J x := by
    refine (LinearMap.congr_fun hL (A.rangeRestrict x)).trans ?_
    have he : A (g (A.rangeRestrict x)) = A x := congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict x))
    have hh := P.kill (g (A.rangeRestrict x)-x) (show A _ = 0 by rw [map_sub,he,sub_self])
    rwa [map_sub,sub_eq_zero] at hh
  obtain ⟨b,hb⟩ := (finite_range fun i => ‖(direction N (v i)).toContinuousLinearMap‖ * C).bddAbove
  refine ⟨‖L.toContinuousLinearMap‖ * max b 0,fun z hz => ?_⟩
  rw [← he]
  refine (L.toContinuousLinearMap.le_opNorm (A z)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (le_max_right ..)).mpr fun i => ?_
  obtain ⟨c,hc,he⟩ := hz i
  rw [map_sub,sub_eq_zero] at he
  change ‖direction N (v i) z‖ ≤ _
  rw [he]
  exact ((direction N (v i)).toContinuousLinearMap.le_opNorm c).trans
    ((mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ((hb (mem_range_self i)).trans (le_max_left ..)))

end OffsetProjection
end
end ZilberPink.Coordinates.JointCusp
