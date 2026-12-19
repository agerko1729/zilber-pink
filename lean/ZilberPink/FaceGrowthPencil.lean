import ZilberPink.JointCuspRay
import ZilberPink.ComparableEndsRays

/-! # Pencils on translated faces of a logarithmic cone -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix Filter NormedSpace Set WeightEstimate HalfplaneProduct HodgeMinors
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

def faceIndex (I : Finset (Fin k)) : Fin k → ℕ := fun i => if i ∈ I then 1 else 0

def face (N : Fin k → Mat r) (I : Finset (Fin k)) : Mat r := generator N (index (faceIndex I))

def CommonWeights (N : Fin k → Mat r) (D : Chains (generator N (index 1))) : Prop :=
  ∀ (I : Finset (Fin k)), I.Nonempty → ∃ E : Chains (face N I), ∀ j, E.level j = D.level j

def rayAt (I : Finset (Fin k)) (z : Vec k) (t : ℂ) : Vec k := z + t • index (faceIndex I)

theorem rayAt_apply (I : Finset (Fin k)) (z : Vec k) (t : ℂ) (i : Fin k) :
    rayAt I z t i = if i ∈ I then z i + t else z i := by
  by_cases h : i ∈ I <;> simp [rayAt,index,faceIndex,h]

theorem rayAt_down (I : Finset (Fin k)) (z : Vec k) (t : ℂ) :
    down (rayAt I z t) = fun i => if i ∈ I then down z i * Complex.exp (turn*t) else down z i := by
  funext i
  by_cases h : i ∈ I <;> simp [down,rayAt_apply,h,mul_add,Complex.exp_add]

theorem Pencils.face_shift (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    (I : Finset (Fin k)) (z : Vec k) (hz : ∀ i, if i ∈ I then 0 ≤ (z i).im else 0 < (z i).im)
    {y : Vec d} (hy : y ∈ Metric.ball 0 1) :
    Shift w a Q (fun t => H (rayAt I z t,y)) (exp (face N I)) := by
  let f := fun t : ℂ => (rayAt I z t,y)
  have hf (t : ℂ) : AnalyticAt ℂ f t := (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).prod analyticAt_const
  have hh (t : ℂ) (ht : 0 < t.im) : rayAt I z t ∈ upper k := by
    intro i
    rw [rayAt_apply]
    by_cases h : i ∈ I
    · rw [if_pos h,Complex.add_im]; exact add_pos_of_nonneg_of_pos (by simpa [h] using hz i) ht
    simpa [h] using hz i
  refine ⟨fun t ht => (h.marked (f t) ⟨hh _ ht,hy⟩).curve (hf _),?_,?_,h.isometry_ray hn (faceIndex I)⟩
  · intro t ht
    have he : down (rayAt I z (t+1)) = down (rayAt I z t) := by
      rw [rayAt_down,rayAt_down,mul_add,mul_one,Complex.exp_add,turn,Complex.exp_two_pi_mul_I,mul_one]
    have ha := (h.agree hn (hh (t+1) (by simpa using ht)) (hh t ht) hy he).1
    have hb := congrArg (action N (rayAt I z (t+1)) * ·) ha
    simp only [← mul_assoc,← action_add hn.commute,add_neg_cancel,action_zero,one_mul] at hb
    rw [show rayAt I z (t+1) + -(rayAt I z t) = index (faceIndex I) by unfold rayAt; rw [add_smul,one_smul];abel] at hb
    exact hb
  have hr : (face N I).map (starRingEnd ℂ) = face N I := hn.rational_ray _ (starRingAut (R := ℂ))
  simpa only [expFlow,Complex.ofReal_one,one_smul] using expFlow_real hr 1

end
end ZilberPink.Coordinates.JointCusp
