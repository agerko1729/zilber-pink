import ZilberPink.WallPlotRegion
import ZilberPink.JointDiskLift

/-! # Normalizing a joint marking after a cyclic cover -/

namespace ZilberPink.Coordinates.WallPlot

open Set Filter WeightEstimate NormedSpace
open scoped Topology Matrix.Norms.Elementwise

variable {d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ × Vec d → Mat r} (h : ∀ x ∈ upper d, MarkedSource w a Q H x)

include h

private theorem along {y : Vec d} (hy : y ∈ Metric.ball 0 1) {z : ℂ} (hz : 0 < z.im) :
    PuncturedLine.HorizontalAt w a Q (fun t => H (t,y)) z :=
  (h (z,y) ⟨hz,hy⟩).curve (q := fun t => (t,y)) (analyticAt_id.prod analyticAt_const)

theorem pencils {T : RationalChange r} (hI : T.integral)
    (hQ : ∀ v u, pairing Q (T.l.mulVec v) (T.l.mulVec u) = pairing Q v u)
    (hT : ∀ x : upper d, H (deck d x) = T.l * H x) :
    ∃ (m : ℕ) (N : Mat r), 0 < m ∧ Pencils w a Q (fun y z => H (scale m (z,y))) N ∧
      Pencils.Joint a (fun y z => H (scale m (z,y))) := by
  have hreal : T.l.map (starRingEnd ℂ) = T.l := by
    ext i j
    obtain ⟨q,hq⟩ := T.l_rat i j
    simp [← hq]
  have hs (y : Vec d) (hy : y ∈ Metric.ball 0 1) : Shift w a Q (fun t => H (t,y)) T.l :=
    ⟨fun _ hz => along h hy hz,fun z hz => hT ⟨(z,y),hz,hy⟩,hreal,hQ⟩
  have h₀ := hs 0 (Metric.mem_ball_self zero_lt_one)
  obtain ⟨m,N,hm,hn,he,_,hr⟩ := h₀.exists_logarithm hI
  let F := H ∘ scale m
  have hf (x : ℂ × Vec d) (hx : x ∈ upper d) : MarkedSource w a Q F x :=
    (h (scale m x) ⟨im_pos hm hx.1,hx.2⟩).comp (analytic_scale m x)
  have hb := Metric.ball_mem_nhds (0:Vec d) zero_lt_one
  refine ⟨m,N,hm,⟨hn,hr,?_,?_⟩,?_⟩
  · filter_upwards [hb] with y hy
    rw [he]
    refine ⟨fun _ hz => along hf hy hz,?_,real_pow hreal m,h₀.isometry_power m⟩
    intro z hz
    change H ((m:ℂ)*(z+1),y) = T.l^m * H ((m:ℂ)*z,y)
    rw [mul_add,mul_one]
    exact (hs y hy).iterate m _ (im_pos hm hz)
  · refine ⟨_,hb,fun z hz y c hc => ?_⟩
    exact (hf (z,c • y) ⟨hz,hc⟩).curve (q := fun t => (z,t • y))
      (analyticAt_const.prod (analyticAt_id.smul analyticAt_const))
  filter_upwards [hb] with y hy z hz
  exact (hf (z,y) ⟨hz,hy⟩).frame

end ZilberPink.Coordinates.WallPlot
