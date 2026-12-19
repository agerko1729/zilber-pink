import ZilberPink.FineCoordinates
import ZilberPink.FineInverse

/-!
# An implicit map preserving independent coordinates
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem.TangentLift

variable {N} {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} (T : N.TangentLift a j)

def remainder := ContinuousLinearMap.id ℂ (Vec n) - T.D.comp (selectMap j)

def map (w : Vec n) := (w - x a) + T.remainder (N.delta a w - (w - x a))

theorem map_center : T.map (x a) = 0 := by simp [map,delta]

theorem map_analytic (w : Vec n) : AnalyticAt ℂ T.map w :=
  (analyticAt_id.sub analyticAt_const).add ((T.remainder.analyticAt _).comp
    ((N.delta_analytic _ _).sub (analyticAt_id.sub analyticAt_const)))

theorem map_projects (w : Vec n) : selectMap j (T.map w) = selectMap j (w - x a) := by
  simp only [map,remainder,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_add,map_sub,T.projection,sub_self,add_zero]

theorem map_tangent (w : Vec n) : T.map w ∈ N.tangentSpace a ↔ N.delta a w ∈ N.tangentSpace a := by
  have he : T.map w = N.delta a w - T.D (selectMap j (N.delta a w - (w - x a))) := by
    simp only [map,remainder,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    abel
  have ht := T.tangent (selectMap j (N.delta a w - (w - x a)))
  rw [he]
  exact ⟨fun h => by simpa only [sub_add_cancel] using (N.tangentSpace a).add_mem h ht,
    fun h => (N.tangentSpace a).sub_mem h ht⟩

theorem map_bound (w : Vec n) :
    ‖fderiv ℂ T.map w - ContinuousLinearMap.id ℂ (Vec n)‖ ≤
      (1 + dimension N.s) * ‖fderiv ℂ (N.delta a) w - ContinuousLinearMap.id ℂ (Vec n)‖ := by
  have hi := (hasFDerivAt_id (𝕜 := ℂ) w).sub_const (x a)
  have hd := hi.add (T.remainder.hasFDerivAt.comp w ((N.delta_analytic a w).differentiableAt.hasFDerivAt.sub hi))
  rw [show fderiv ℂ T.map w = _ from hd.fderiv,add_sub_cancel_left]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply T.remainder.opNorm_le_bound (by positivity)
  intro v
  have hp : ‖selectMap j v‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v (j i)
  have hD := (T.D.le_opNorm (selectMap j v)).trans (mul_le_mul T.bound hp (norm_nonneg _) (Nat.cast_nonneg _))
  change ‖v - T.D (selectMap j v)‖ ≤ _
  rw [add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hD)

end MaximalSystem.TangentLift
end
end ZilberPink.Precision.Locus
