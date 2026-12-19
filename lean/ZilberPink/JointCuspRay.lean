import ZilberPink.JointCuspAgreement
import ZilberPink.JointCuspScale

/-! # Horizontal pencils on positive integral rays in the logarithmic cone -/

namespace ZilberPink.Coordinates.JointCusp

open Set Filter HodgeMinors Matrix NormedSpace HalfplaneProduct
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

def index (m : Fin k → ℕ) : Vec k := fun i => m i

theorem Logs.rational_ray (hn : Logs N) (m : Fin k → ℕ) (σ : ℂ ≃+* ℂ) :
    σ.mapMatrix (generator N (index m)) = generator N (index m) := by
  rw [generator,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext j l
  change σ ((m i:ℂ)*N i j l) = (m i:ℂ)*N i j l
  have he : σ (N i j l) = N i j l := congrFun (congrFun (hn.rational i σ) j) l
  rw [map_mul,map_natCast,he]

theorem down_ray (m : Fin k → ℕ) (z : ℂ) :
    down (z • index m) = fun i => Complex.exp (turn*z)^m i := by
  funext i
  change Complex.exp (turn*(z*(m i:ℂ))) = _
  rw [← mul_assoc,mul_comm (turn*z),Complex.exp_nat_mul]

variable (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
include h hn

theorem Pencils.isometry_ray (m : Fin k → ℕ) (v u : Vec r) :
    pairing Q ((action N (index m)).mulVec v) ((action N (index m)).mulVec u) = pairing Q v u := by
  have hp (i) (n : ℕ) (v u : Vec r) :
      pairing Q ((phase (N i) n).mulVec v) ((phase (N i) n).mulVec u) = pairing Q v u := by
    induction n with
    | zero => simp [phase]
    | succ n ih =>
      rw [Nat.cast_add,Nat.cast_one,add_comm (n:ℂ),phase_add,show phase (N i) 1 = exp (N i) by simp [phase],
        ← mulVec_mulVec,← mulVec_mulVec,h.isometry i,ih]
  have ha (S : Finset (Fin k)) :
      pairing Q ((exp (∑ i ∈ S, index m i • N i)).mulVec v) ((exp (∑ i ∈ S, index m i • N i)).mulVec u) = pairing Q v u := by
    induction S using Finset.induction with
    | empty => simp
    | @insert i S hi ih =>
      rw [action_insert hn.commute hi,← mulVec_mulVec,← mulVec_mulVec,show index m i = (m i:ℂ) from rfl,hp,ih]
  exact ha Finset.univ

theorem Pencils.ray {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) {y : Vec d} (hy : y ∈ Metric.ball 0 1) :
    WeightEstimate.Shift w a Q (fun z => H (z • index m,y)) (exp (generator N (index m))) := by
  let f := fun z : ℂ => (z • index m,y)
  have hf (z : ℂ) : AnalyticAt ℂ f z := (analyticAt_id.smul analyticAt_const).prod analyticAt_const
  have hh (z : ℂ) (hz : 0 < z.im) : z • index m ∈ upper k := by
    intro i
    change 0 < (z * (m i:ℂ)).im
    rw [mul_comm]
    exact WallPlot.im_pos (hm i) hz
  refine ⟨fun z hz => (h.marked (f z) ⟨hh _ hz,hy⟩).curve (hf _),?_,?_,h.isometry_ray hn m⟩
  · intro z hz
    have he : down ((z+1) • index m) = down (z • index m) := by
      rw [down_ray,down_ray,mul_add,mul_one,Complex.exp_add,turn,Complex.exp_two_pi_mul_I,mul_one]
    have ha := (h.agree hn (hh (z+1) (by simpa using hz)) (hh z hz) hy he).1
    have hb := congrArg (action N ((z+1) • index m) * ·) ha
    simp only [← mul_assoc,← action_add hn.commute,add_neg_cancel,action_zero,one_mul] at hb
    rw [show (z+1) • index m + -(z • index m) = index m by rw [add_smul,one_smul];abel] at hb
    exact hb
  have hr : (generator N (index m)).map (starRingEnd ℂ) = generator N (index m) :=
    hn.rational_ray m (starRingAut (R := ℂ))
  simpa only [expFlow,Complex.ofReal_one,one_smul] using expFlow_real hr 1

end
end ZilberPink.Coordinates.JointCusp
