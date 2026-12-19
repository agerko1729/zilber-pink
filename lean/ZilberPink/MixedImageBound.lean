import ZilberPink.MixedImageSelect
import ZilberPink.MixedImageRank

/-!
# A dimension bound for an analytic lift from one open set of interior parameters
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch

theorem of_lift {d : ℕ} {F : Ultrafilter (Vec n)} {f : Vec d → Vec n}
    (ha : AnalyticAt ℂ f 0) (hf : (F : Filter _) ≤ Filter.map f (𝓝 0))
    (hm : ∀ᶠ u in 𝓝 0, f u ∈ S)
    (hr : ∃ᶠ u in 𝓝 0, ∃ Q : ImagePatch n, Q.rank = k ∧ ∀ᶠ v in 𝓝 u, f v ∈ Q.region) :
    ∃ P : ImagePatch n, P.rank ≤ k ∧ P.region ⊆ S ∧ P.core ∈ F := by
  obtain ⟨r,hp,hu⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hm)
  let U := Metric.ball (0 : Vec d) r
  have had : AnalyticOnNhd ℂ f U := fun _ ht => (hu ht).1
  obtain ⟨j,_,hb,he⟩ := exists_generic_rank Metric.isOpen_ball
    (convex_ball _ _).isPreconnected ⟨_,Metric.mem_ball_self hp⟩ had
  let P : ImagePatch n :=
    ⟨j,⟨d,f,U,Metric.isOpen_ball,had,hb⟩,Metric.closedBall 0 (r/2),
      isCompact_closedBall _ _,Metric.closedBall_subset_ball (half_lt_self hp),he⟩
  obtain ⟨u,⟨Q,hq,h⟩,ht⟩ := (hr.and_eventually (Metric.ball_mem_nhds 0 hp)).exists
  have hle : P.rank ≤ k := (rank_le_of_near (P := P) ht h).trans hq.le
  exact ⟨P,hle,by rintro _ ⟨v,hv,rfl⟩; exact (hu hv).2,
    hf (image_mem_map (Metric.closedBall_mem_nhds _ (half_pos hp)))⟩

end ImagePatch
end
end ZilberPink.Coordinates
