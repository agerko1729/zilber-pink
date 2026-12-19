import ZilberPink.ACDAction
import ZilberPink.ACHBranch

/-! # The inverse flow in the descent test -/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Matrix NormedSpace HodgeMinors
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {I : Type} (A : Model I)

def reversed : Model I where
  d := A.d
  W := A.W
  J := A.J
  P := A.P
  N := -A.N
  real u hu := by rw [LinearMap.neg_apply,star_neg,A.real u hu]
  integral := A.integral
  last := A.last
  first := fun u hu => by rw [LinearMap.neg_apply,map_neg,A.first u hu,neg_zero]
  nested := A.nested
  lowers := fun j hj b hb => by rw [LinearMap.neg_apply,map_neg,A.lowers _ hj _ hb,neg_zero]
  tests := A.tests
  opposed := by
    intro j hj a ha hr hp hn b hb hjb hpb
    have he : (-A.N) a = A.N (-a) := by rw [LinearMap.neg_apply,map_neg]
    rw [he] at hn hpb ⊢
    exact A.opposed j hj (-a) (A.W.neg_mem ha) (by rw [star_neg,hr]) (by rw [map_neg,hp,neg_zero]) hn b hb hjb hpb

theorem inverse_flow {r : ℕ} (A : Model (Fin r)) {N : Mat r} (hn : A.N = N.mulVecLin)
    (u : Vec r) (hu : u ∈ A.W) (z : ℂ) :
    A.reversed.flow A.d z u = (phase N (-z)).mulVec u := by
  let M := fun t => (phase (-N) t).mulVecLin
  have he (t : ℂ) : phase (-N) t = phase N (-t) := by simp [phase]
  rw [← he]
  apply A.reversed.flow_eq_action M _ _ _ u hu
  · intro v
    change (phase (-N) 0).mulVec v = v
    simp [phase]
  · intro s t v
    change (phase (-N) (s+t)).mulVec v = (phase (-N) s).mulVec ((phase (-N) t).mulVec v)
    rw [phase_add,mulVec_mulVec]
  intro v
  let F : Mat r →ₗ[ℂ] Vec r :=
    { toFun := fun T => T.mulVec v
      map_add' := fun _ _ => add_mulVec ..
      map_smul' := fun _ _ => smul_mulVec .. }
  have ht : HasDerivAt (fun t : ℂ => exp (t • (-N))) (-N) 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const (-N) (0:ℂ)
  have hh := F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ ht
  change HasDerivAt (fun t => M t v) ((-N).mulVec v) 0 at hh
  rw [neg_mulVec] at hh
  change HasDerivAt _ (-A.N v) 0
  rw [hn]
  exact hh

end
end ZilberPink.Coordinates.WeightDescent.Model
