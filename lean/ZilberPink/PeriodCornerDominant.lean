import ZilberPink.PeriodCornerMaps

/-!
# A punctured lift with image containing a relative open subset
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

open Metric
variable {F : Ultrafilter (Vec n)} {T : Set (Vec n)}

theorem dominant_box (hF : (F : Filter _) ≤ 𝓝 x) (hs : ZerosAt S x) (ht : ZerosAt T x) (hm : S \ T ∈ F) :
    ∃ (d : ℕ) (I : Set (Fin d)) (g : Vec d → Vec n), AnalyticOnNhd ℂ g (ball 0 1) ∧
      g 0 = x ∧ (F : Filter _) ≤ Filter.map g (𝓝[box I] 0) ∧ MapsTo g (box I) (S \ T) ∧
      ∃ z ∈ S \ T, g '' box I ∈ 𝓝[S \ T] z := by
  obtain ⟨G,hG,hm',hcl⟩ := perturb_ultra hF hm
  obtain ⟨d,I,g,hg,h₀,hl,he⟩ := exists_box hG hs ht hm'
  have hv (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
      g '' closedBall 0 r ∈ F ∧ ∃ z ∈ S \ T, g '' closedBall 0 r ∈ 𝓝[S \ T] z :=
    hcl _ (hl (image_mem_map (closedBall_mem_nhds _ hr)))
      ((isCompact_closedBall _ _).image_of_continuousOn
        (hg.continuousOn.mono (closedBall_subset_ball hr'))).isClosed
  refine ⟨d,I,g,hg,h₀,?_,fun u hu => (he u hu.1).mpr hu.2,?_⟩
  · intro U hU
    have hh : ∀ᶠ t in 𝓝 0, t ∈ box I → g t ∈ U := eventually_nhdsWithin_iff.mp hU
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
    let c := min (r/2) (1/2)
    have hc : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hc' : c < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    filter_upwards [(hv c (lt_min (half_pos hr) (by norm_num)) hc).1,hm] with y hy h
    obtain ⟨u,hu,rfl⟩ := hy
    have hp := closedBall_subset_ball hc hu
    exact hs (closedBall_subset_ball hc' hu) ⟨hp,(he u hp).mp h⟩
  obtain ⟨z,hz,hu⟩ := (hv (1/2) (by norm_num) (by norm_num)).2
  refine ⟨z,hz,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with y hy hm
  obtain ⟨u,hu,rfl⟩ := hy
  have hp := closedBall_subset_ball (show (1/2:ℝ) < 1 by norm_num) hu
  exact ⟨u,⟨hp,(he u hp).mp hm⟩,rfl⟩

end ArcResolution
end
end ZilberPink.Coordinates
