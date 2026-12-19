import ZilberPink.MetricFamilyWeight

/-!
# Exact midpoints in a limit of spaces with arbitrarily small midpoint defects
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace MetricFamily
open Trace.Rectangle
variable {I : Type} (S : MetricFamily I)

/-- Existence of a positive function tending to zero avoids any
    completeness assumption on the individual lattices. -/
theorem hasMidpoints {r : I → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r S.l (𝓝 0))
    (h : ∀ i (a b z w : S.X i), DoubleTest a b z w) : HasMidpoints S.Point := by
  intro a b
  have hw := S.weighted (fun i x y z w _ ht' => (h i x y z w).weight ht') a b
  choose u hu using fun i => (h i (a.val i) (b.val i) (a.val i) (b.val i)).approximates _ (hr i)
  let z : S.Point := ⟨u,S.point_of_penalty a b u ((ht.eventually (gt_mem_nhds zero_lt_one)).mono
    fun i hi => ((hu i).trans hi).le)⟩
  have hz : penalty a b z ≤ 0 :=
    le_of_tendsto_of_tendsto' (S.penalty_limit a b z) ht (fun i => (hu i).le)
  exact ⟨z,hw.midpoint (hz.antisymm (penalty_nonneg _ _ _))⟩

theorem hasMidpoints_of_mids (h : ∀ i, HasMidpoints (S.X i)) : HasMidpoints S.Point := by
  intro a b
  choose u hu using fun i => h i (a.val i) (b.val i)
  have hs : ∀ i, penalty (a.val i) (b.val i) (u i) ≤ 1 := by
    intro i
    have ha := hu i (a.val i)
    have hb := hu i (b.val i)
    rw [dist_self,dist_comm (b.val i) (a.val i),dist_comm (u i)] at ha
    rw [dist_self,dist_comm (u i)] at hb
    unfold penalty
    linarith only [ha,hb]
  let z : S.Point := ⟨u,S.point_of_penalty a b u (.of_forall hs)⟩
  refine ⟨z,fun w => ?_⟩
  exact le_of_tendsto_of_tendsto' ((((S.limit z w).pow 2).const_mul 4).add ((S.limit a b).pow 2))
    ((((S.limit a w).pow 2).add ((S.limit b w).pow 2)).const_mul 2) (fun i => hu i (w.val i))

end MetricFamily

end
end ZilberPink.Transport
