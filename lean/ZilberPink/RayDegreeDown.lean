import ZilberPink.RayDegreeAnalytic

/-!
# Freezing a face costs exponentially little in its smallest height
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k d : ℕ}

def arg (z : Vec k) (u : Vec d) : Args k d := ((down z,u),fun i => (z i).re)

def freeze (I : Index k) (x : Args k d) : Args k d :=
  ((fun i => if i ∈ I then 0 else x.1.1 i,x.1.2),x.2)

theorem freeze_box (I : Index k) {x : Args k d} {R ε : ℝ} (hx : x ∈ box k d R ε) :
    freeze I x ∈ box k d R ε := by
  refine ⟨?_,hx.2⟩
  have he : max ‖x.1.1‖ ‖x.1.2‖ ≤ ε := by simpa [Prod.norm_def] using hx.1
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  have h := (max_le_iff.mp he).1
  refine ⟨(pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mpr fun i => ?_,(max_le_iff.mp he).2⟩
  by_cases hi : i ∈ I
  · simpa [freeze,hi] using (norm_nonneg _).trans h
  simpa [freeze,hi] using (norm_le_pi_norm x.1.1 i).trans h

theorem down_bound (z : Vec k) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ (z i).im) :
    ‖down z i‖ ≤ Real.exp (-t) := by
  rw [down,Complex.norm_exp,Real.exp_le_exp]
  simp [HodgeMinors.turn,Complex.mul_re,Complex.mul_im]
  nlinarith only [hh,ht,Real.two_le_pi]

theorem freeze_dist (z : Vec k) (u : Vec d) (I : Index k) {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ i ∈ I, t ≤ (z i).im) : dist (arg z u) (freeze I (arg z u)) ≤ Real.exp (-t) := by
  simp only [freeze,arg,Prod.dist_eq,dist_self,max_le_iff]
  have hp := (Real.exp_pos (-t)).le
  refine ⟨⟨?_,hp⟩,hp⟩
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun i => ?_
  by_cases hi : i ∈ I
  · simpa [hi] using down_bound z i ht (hh _ hi)
  simpa [hi] using hp
end
end ZilberPink.Coordinates.JointCusp.RayDegree
