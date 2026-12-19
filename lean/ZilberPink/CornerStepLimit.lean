import ZilberPink.CornerStepColumns
import ZilberPink.WeilBandConjugate

/-! # Convergence of the rescaled columns of the two filtration steps -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Matrix Filter HodgeMinors WeightEstimate WeilBand
open scoped Topology
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {N B : Mat r} (D : Chains N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hn : IsNilpotent N)
    (P : Pick a p B) (Q : Pick a (w+1-p) B) (τ : Equiv.Perm (Fin r))

include hn in
theorem ray_column {j : ℤ} {v : Vec r} (hv : v ∈ D.level j) :
    Limit (fun n => (radius n:ℂ)^(-j) • (D.change hr n).l.mulVec ((phase N (vertical n)).mulVec v)) := by
  have h := tendsto_action (tendsto_const_nhds (x := phase N Complex.I)) (D.leading_limit hr ((D.mem_level ..).mp hv))
  refine ⟨_,h.congr' (Eventually.of_forall fun n => ?_)⟩
  dsimp only
  rw [mulVec_smul,mulVec_mulVec,mulVec_mulVec,D.change_flow hr hn]

def normalized (m : Fin r → ℤ) (n : ℕ) : Mat r :=
  (D.change hr n).l * columns P Q τ (phase N (vertical n)) * diagonal (fun i => (radius n:ℂ)^(-chosen P Q τ m m i))

include hn in
theorem normalized_limit {m : Fin r → ℤ} (hP : Filtered.AdaptedBasis P.c D.level m)
    (hQ : Filtered.AdaptedBasis Q.c D.level m) : Limit (normalized D hr P Q τ m) := by
  have hc (j : Fin r) : Limit (fun n => (normalized D hr P Q τ m n).col j) := by
    by_cases hj : p ≤ a j
    · apply (ray_column D hr hn (hP.column (P.e j))).congr
      refine Eventually.of_forall fun n => ?_
      funext i
      simp only [normalized,col_apply,mul_diagonal]
      simp only [columns,chosen,hj,if_true,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul]
      exact mul_comm ..
    obtain ⟨u,hu⟩ := ray_column D hr hn (hQ.column (Q.e (τ j)))
    refine ⟨_,hu.star.congr' (Eventually.of_forall fun n => ?_)⟩
    dsimp only
    rw [star_smul,star_zpow₀,show star (radius n:ℂ) = _ from Complex.conj_ofReal _,
      ← bar_action,bar_left]
    funext i
    simp only [normalized,col_apply,mul_diagonal]
    simp only [columns,chosen,hj,if_false,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul]
    exact mul_comm ..
  choose u hu using hc
  exact ⟨fun i j => u j i,tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp (hu j) i⟩

end
end ZilberPink.Coordinates.JointCusp.Corner
