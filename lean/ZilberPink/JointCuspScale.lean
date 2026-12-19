import ZilberPink.JointCuspPencils

/-! # Independent power maps in normal crossing coordinates -/

namespace ZilberPink.Coordinates.JointCusp

open NormedSpace HalfplaneProduct HodgeMinors WeightEstimate
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {k d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {e : Fin k → RationalChange r}

def scale (m : Fin k → ℕ) (z : Vec k) : Vec k := fun i => (m i:ℂ)*z i

def power (m : Fin k → ℕ) (z : Vec k) : Vec k := fun i => z i ^ m i

theorem analytic_scale (m : Fin k → ℕ) (z : Vec k) : AnalyticAt ℂ (scale m) z :=
  analyticAt_pi_iff.mpr fun i => analyticAt_const.fun_mul (analyticAt_pi_iff.mp analyticAt_id i)

theorem down_scale (m : Fin k → ℕ) (z : Vec k) : down (scale m z) = power m (down z) := by
  funext i
  unfold down scale power
  rw [mul_left_comm,Complex.exp_nat_mul]

theorem scale_mem {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) {z : Vec k} (hz : z ∈ upper k) :
    scale m z ∈ upper k := fun i => WallPlot.im_pos (hm i) (hz i)

theorem scale_shift (m : Fin k → ℕ) (z : Vec k) (i : Fin k) :
    scale m (z + Pi.single i 1) = scale m z + Pi.single i (m i:ℂ) := by
  funext j
  by_cases h : j = i <;> simp [scale,h,mul_add]

theorem Pencils.scaled (h : Pencils w a Q H (fun i => (e i).l)) {m : Fin k → ℕ}
    (hm : ∀ i, 0 < m i) (he : ∀ i, exp (N i) = (e i).l ^ m i) :
    Pencils w a Q (fun x => H (scale m x.1,x.2)) (fun i => exp (N i)) := by
  let f := fun x : Vec k × Vec d => (scale m x.1,x.2)
  have hf (x) : AnalyticAt ℂ f x := ((analytic_scale m _).comp analyticAt_fst).prod analyticAt_snd
  have h' (x) (hx : x ∈ region k d) : f x ∈ region k d := ⟨scale_mem hm hx.1,hx.2⟩
  refine ⟨fun x hx => (h.marked _ (h' x hx)).comp (hf x),?_,?_,?_⟩
  · intro x hx i
    have hi := (h.restrict (h' x hx) i).iterate (m i) _ ((h' x hx).1 i)
    simp only [update_shift,Function.update_eq_self] at hi
    change H (scale m (x.1+Pi.single i 1),x.2) = exp (N i) * H (scale m x.1,x.2)
    rw [scale_shift,he]
    exact hi
  · intro i
    change (exp (N i)).map _ = exp (N i)
    rw [he]
    exact real_pow (h.real i) _
  intro i u v
  change pairing Q ((exp (N i)).mulVec u) ((exp (N i)).mulVec v) = _
  rw [he]
  exact (h.restrict (base k d).property i).isometry_power (m i) u v

end
end ZilberPink.Coordinates.JointCusp
