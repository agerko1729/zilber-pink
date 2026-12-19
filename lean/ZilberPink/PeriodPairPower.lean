import ZilberPink.JointCuspScale
import ZilberPink.LiftWallLimit

/-!
# Taking powers of selected turns and descending a vertical ray
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace JointCusp

open WeightEstimate HalfplaneProduct Wall
variable {k d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {e : Fin k → RationalChange r}

theorem Pencils.powered (h : Pencils w a Q H (fun i => (e i).l)) {m : Fin k → ℕ}
    (hm : ∀ i, 0 < m i) :
    Pencils w a Q (fun x => H (scale m x.1,x.2)) (fun i => (e i ^ m i).l) := by
  let f := fun x : Vec k × Vec d => (scale m x.1,x.2)
  have hf (x) : AnalyticAt ℂ f x := ((analytic_scale m _).comp analyticAt_fst).prod analyticAt_snd
  have h' (x) (hx : x ∈ region k d) : f x ∈ region k d := ⟨scale_mem hm hx.1,hx.2⟩
  refine ⟨fun x hx => (h.marked _ (h' x hx)).comp (hf x),?_,?_,?_⟩
  · intro x hx i
    have hi := (h.restrict (h' x hx) i).iterate (m i) _ ((h' x hx).1 i)
    simp only [update_shift,Function.update_eq_self] at hi
    change H (scale m (x.1+Pi.single i 1),x.2) = (e i ^ m i).l * H (scale m x.1,x.2)
    rw [scale_shift,RationalChange.pow_l]
    exact hi
  · intro i
    change ((e i ^ m i).l).map _ = (e i ^ m i).l
    rw [RationalChange.pow_l]
    exact real_pow (h.real i) _
  intro i u v
  change pairing Q (((e i ^ m i).l).mulVec u) (((e i ^ m i).l).mulVec v) = _
  rw [RationalChange.pow_l]
  exact (h.restrict (base k d).property i).isometry_power (m i) u v

def headPower (d m : ℕ) : Fin (d+1) → ℕ := Fin.cons m (fun _ => 1)

def wallRay (m : ℕ) (z : Vec d) (y : ℝ) : Vec (d+1) := Fin.cons (radial y ^ m) (down z)

theorem down_wall (m : ℕ) (z : Vec d) (y : ℝ) :
    down (scale (headPower d m) (Fin.cons ((y:ℂ)*Complex.I) z)) = wallRay m z y := by
  rw [down_scale]
  apply funext
  rw [Fin.forall_fin_succ]
  simp [power,headPower,wallRay,down,radial]

theorem down_head (z : Vec d) (y : ℝ) :
    down (Fin.cons ((y:ℂ)*Complex.I) z) = wallRay 1 z y := by
  apply funext
  rw [Fin.forall_fin_succ]
  simp [wallRay,down,radial]

theorem wallRay_mem {m : ℕ} (hm : 0 < m) {z : Vec d} (hz : z ∈ upper d) {y : ℝ} (hy : 0 < y) :
    wallRay m z y ∈ PuncturedCube.region (d+1) := by
  rw [← down_wall]
  exact down_mem (scale_mem (Fin.cases hm (fun _ => Nat.zero_lt_one)) (cons_upper hz (by simpa using hy)).1)

end JointCusp
end
end ZilberPink.Coordinates
