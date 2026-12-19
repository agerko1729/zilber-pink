import ZilberPink.MetricFamily

/-!
# Four-point inequalities in the pointed ultralimit
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace MetricFamily
open Trace.Rectangle
variable {I : Type} (S : MetricFamily I)

theorem penalty_limit (a b z : S.Point) :
    Tendsto (fun i => penalty (a.val i) (b.val i) (z.val i)) S.l (𝓝 (penalty a b z)) :=
  ((((S.limit a z).pow 2).add ((S.limit b z).pow 2)).const_mul 2).sub ((S.limit a b).pow 2)

theorem weighted (h : ∀ i (a b : S.X i), WeightedTest a b) (a b : S.Point) : WeightedTest a b := by
  intro z w t ht
  exact le_of_tendsto_of_tendsto' (((S.limit z w).pow 2).const_mul (4*t))
    (((S.penalty_limit a b z).add ((S.penalty_limit a b w).const_mul t)).const_mul (1+t))
    (fun i => h i (a.val i) (b.val i) (z.val i) (w.val i) t ht)

theorem point_of_penalty (a b : S.Point) (u : ∀ i, S.X i)
    (h : ∀ᶠ i in (S.l : Filter I), penalty (a.val i) (b.val i) (u i) ≤ 1) :
    ∃ C : ℝ, ∀ᶠ i in (S.l : Filter I), dist (u i) (S.base i) ≤ C := by
  obtain ⟨c,hc⟩ := a.property
  refine ⟨c + dist a b + 2,?_⟩
  have hd := (S.limit a b).eventually (gt_mem_nhds (lt_add_one (dist a b)))
  filter_upwards [h,hc,hd] with i hi hi' hd'
  have ht := (penalty_doubles (a.val i) (b.val i) (u i)).trans hi
  have he : 2*dist (a.val i) (u i) - dist (a.val i) (b.val i) ≤ 1 := by nlinarith only [ht]
  linarith only [he,hi',hd',dist_triangle (u i) (a.val i) (S.base i),dist_comm (u i) (a.val i),
    dist_nonneg (x := a) (y := b)]

end MetricFamily

end
end ZilberPink.Transport
