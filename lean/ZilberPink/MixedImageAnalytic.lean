import ZilberPink.MixedImageRank
import ZilberPink.MixedImageGerms

/-!
# Analytic equations from holomorphic parametrizations at every approach to a point
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

/-- Every approach inside S is attained arbitrarily near the center
    of a holomorphic chart whose image lies locally in the closure. -/
def AnalyticReach (S : Set (Vec n)) (x : Vec n) : Prop :=
  ∀ F : Ultrafilter (Vec n), (F : Filter _) ≤ 𝓝 x → S ∈ F →
    ∃ (d : ℕ) (f : Vec d → Vec n), AnalyticAt ℂ f 0 ∧
      (F : Filter _) ≤ Filter.map f (𝓝 0) ∧ ∀ᶠ u in 𝓝 0, f u ∈ closure S

theorem AnalyticReach.charted (h : AnalyticReach S x) : ImagePatch.Charted S x n := by
  intro F hF hs
  obtain ⟨d,f,ha,hm,hf⟩ := h F hF hs
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hf)
  let U := Metric.ball (0 : Vec d) r
  have had : AnalyticOnNhd ℂ f U := fun _ ht => (hu ht).1
  obtain ⟨k,hk,hb,he⟩ := ImagePatch.exists_generic_rank Metric.isOpen_ball
    (convex_ball _ _).isPreconnected ⟨_,Metric.mem_ball_self hr⟩ had
  let P : ImagePatch n :=
    ⟨k,⟨d,f,U,Metric.isOpen_ball,had,hb⟩,Metric.closedBall 0 (r/2),
      isCompact_closedBall _ _,Metric.closedBall_subset_ball (half_lt_self hr),he⟩
  exact ⟨P,hk,by rintro _ ⟨v,hv,rfl⟩; exact (hu hv).2,
    hm (image_mem_map (Metric.closedBall_mem_nhds _ (half_pos hr)))⟩

theorem AnalyticReach.zerosAt (h : AnalyticReach S x) : ZerosAt (closure S) x :=
  h.charted.zerosAt
end
end ZilberPink.Coordinates
