import ZilberPink.JointCuspOpposition
import ZilberPink.ComparableEndsRays

/-! # Common limiting Hodge and weight filtrations for commuting logarithms -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix NormedSpace WeightEstimate Set Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {M B : Mat r} {D : Chains M}

structure Grading (D : Chains M) (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (N : Fin k → Mat r) : Prop where
  logs : Logs N
  rational : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix M = M
  lim : D.LimitFiltration w a B
  lowers : ∀ i j, MapsTo (N i).mulVec (D.level j) (D.level (j-2))
  trans : ∀ i j, MapsTo (N i).mulVec (step a B j) (step a B (j-1))

theorem Pencils.grading (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
    {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) (D : Chains (generator N (index m))) :
    Grading D w a (F 0) N :=
  ⟨hn,hn.rational_ray m,(h.limitFiltration hn hF hm D).self_of_nhds,
    fun i j _ hv => h.lowers_weight hn hm D i j hv,(h.lowers hn hF).self_of_nhds⟩

def direction (N : Fin k → Mat r) (v : Vec r) : Vec k →ₗ[ℂ] Vec r where
  toFun t := (generator N t).mulVec v
  map_add' _ _ := by simp only [generator,Pi.add_apply,add_smul,Finset.sum_add_distrib,add_mulVec]
  map_smul' _ _ := by simp only [generator,Pi.smul_apply,smul_eq_mul,← smul_smul,← Finset.smul_sum,smul_mulVec,RingHom.id_apply]

theorem Logs.star_direction (h : Logs N) {v : Vec r} (hv : star v = v) (z : Vec k) :
    direction N v (star z) = star (direction N v z) := by
  change (generator N (star z)).mulVec v = star ((generator N z).mulVec v)
  simp only [generator,sum_mulVec,smul_mulVec,Pi.star_apply,star_sum,star_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_action (h.rational i (starRingAut (R := ℂ))),hv]

theorem Logs.commutes (h : Logs N) (z t : Vec k) : Commute (generator N z) (action N t) := by
  have he : Commute (generator N z) (generator N t) :=
    Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      ((h.commute i j).smul_left _).smul_right _
  exact he.exp_right

namespace Grading

variable (h : Grading D w a B N) {j : ℤ} {v : Vec r}
include h

theorem lower_weight (z : Vec k) (hv : v ∈ D.level j) : (generator N z).mulVec v ∈ D.level (j-2) := by
  rw [generator,sum_mulVec]
  refine (D.level _).sum_mem fun i _ => ?_
  rw [smul_mulVec]
  exact (D.level _).smul_mem _ (h.lowers i j hv)

theorem lower_step (z : Vec k) (hv : v ∈ stepSpace a B j) : (generator N z).mulVec v ∈ stepSpace a B (j-1) := by
  rw [generator,sum_mulVec]
  refine (stepSpace _ _ _).sum_mem fun i _ => ?_
  rw [smul_mulVec]
  exact (stepSpace _ _ _).smul_mem _ (h.trans i j hv)

end Grading
end
end ZilberPink.Coordinates.JointCusp
