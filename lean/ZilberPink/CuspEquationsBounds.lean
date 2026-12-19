import ZilberPink.FaceGrowthFinite
import ZilberPink.FaceGrowthFunctor
import ZilberPink.BoundedVectors

/-!
# Finiteness with bounded logarithmic offsets

This local estimate on the principal logarithms is sufficient for
analytic count equations. Common face weights imply it.
-/

namespace ZilberPink.Coordinates.JointCusp

open WeightEstimate Matrix HodgeMinors Set Filter NormedSpace
open scoped Topology

variable {k d r : ℕ} {N : Fin k → Mat r} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {D : Chains (generator N (index 1))}

def BoundedOffsets (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : Vec k × Vec d → Mat r) (N : Fin k → Mat r) : Prop :=
  ∀ K : ℕ, ∃ (C : ℝ) (S : Finset (Vec r)), ∀ᶠ x in 𝓝 (0:Vec k × Vec d), divisor x ≠ 0 →
    ∀ v ∈ boundedVectors a Q (H (lifts x.1,x.2)) K, v ∈ S ∧
      ∃ c : Vec k, ‖c‖ ≤ C ∧ direction N v (lifts x.1-c) = 0

theorem lifts_large (B : ℝ) : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), divisor x ≠ 0 → ∀ i, B ≤ (lifts x.1 i).im := by
  have hh := eventually_nhdsWithin_iff.mp (logCoord_im.eventually (eventually_ge_atTop B))
  have ht : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ i, x.1 i ≠ 0 → B ≤ (lifts x.1 i).im := by
    refine eventually_all.mpr fun i => ?_
    have he : Tendsto (fun t : Vec k × Vec d => t.1 i) (𝓝 0) (𝓝 0) := ((continuous_apply i).comp continuous_fst).tendsto 0
    exact he.eventually hh
  exact ht.mono fun _ hi h j => hi _ (divisor_ne.mp h j)

theorem Pencils.boundedOffsets_of_common (h : Pencils 0 a Q H (fun i => exp (N i))) (hn : Logs N)
    (hF : Unwinds a H N F) (hc : CommonWeights N D) (hk : 0 < k) : BoundedOffsets a Q H N := by
  intro K
  obtain ⟨B,ε,C,S,hε,hh⟩ := h.finite_common hn hF hc (p := 0) (by simp) hk 1 K
  refine ⟨C,S,?_⟩
  filter_upwards [lifts_large B,Metric.ball_mem_nhds (0:Vec k × Vec d) hε] with x hz hx he v hv
  have hy := (max_lt_iff.mp (mem_ball_zero_iff.mp hx)).2
  have hs := hh _ _ (hz he) (fun _ => logCoord_re _) hy v hv.1 hv.2.1 hv.2.2
  exact ⟨hs.1,hs.2.1⟩

theorem Pencils.level_of_offset (h : Pencils 0 a Q H (fun i => exp (N i))) (hn : Logs N)
    (D : Chains (generator N (index 1))) {C : ℝ} {z c : Vec k} {v : Vec r}
    (hv : WeightDescent.Integral v) (hz : ∀ i, C+1 ≤ (z i).im) (hc : ‖c‖ ≤ C)
    (he : direction N v (z-c) = 0) : v ∈ D.level 0 := by
  have hu (j : Fin k) : 0 < ((z-c) j).im := by
    rw [Pi.sub_apply,Complex.sub_im,sub_pos]
    exact (Complex.im_le_norm _).trans_lt ((norm_le_pi_norm _ _).trans_lt (hc.trans_lt ((lt_add_one _).trans_le (hz j))))
  obtain ⟨m,hm,hv⟩ := exists_positive_index (hn.rational_kernel hv) he hu
  obtain ⟨E⟩ := exists_chains (hn.rational_ray m) (nilpotent_generator hn.commute hn.nilp _)
  rw [h.level_eq hn (fun _ => zero_lt_one) hm D E]
  change (generator N (index m)).mulVec v = 0 at hv
  exact E.level_of_killed (l := 0) (by simpa using hv)

end ZilberPink.Coordinates.JointCusp
