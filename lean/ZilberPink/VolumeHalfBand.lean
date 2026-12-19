import ZilberPink.VolumeBandGrid
import ZilberPink.MidpointDyadic

/-!
# Shrinking a closed shift band by the radial midpoint map
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open Trace.Rectangle
variable {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
  (hf : ∀ x y, dist (f x) (f y)^2 = V.E x y)
    (H : HasMidpoints Y) (a : X)
include hf

theorem half_band {r : ℝ} (hr : 0 ≤ r) {x : Y} (hx : x ∈ closure (f '' V.band a r)) :
    H.half (f a) x ∈ closure (f '' V.band a (r/2)) := by
  refine closure_minimal ?_ (isClosed_closure.preimage (H.continuous_half (f a))) hx
  rintro _ ⟨b,hb,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨c,hc,hpen⟩ := V.band_approx hf a b (R := r/2) (by positivity)
    (by rwa [show 2*(r/2) = r by ring]) (sq_pos_of_pos hε)
  refine ⟨f c,mem_image_of_mem _ hc,?_⟩
  have hmid := H.mid (f a) (f b) (f c)
  unfold penalty at hpen
  nlinarith only [hpen,hmid,hε]

theorem point_band {r : ℝ} (hr : 0 ≤ r) {x : Y} (hx : x ∈ closure (f '' V.band a r)) (n : ℕ) :
    H.point (f a) n x ∈ closure (f '' V.band a (r*(1/2:ℝ)^n)) := by
  induction n with
  | zero => simpa [HasMidpoints.point] using hx
  | succ n ih =>
    rw [HasMidpoints.point,pow_succ,show r*((1/2:ℝ)^n*(1/2))=r*(1/2:ℝ)^n/2 by ring]
    exact V.half_band hf H a (by positivity) ih

theorem eventually_point_band {r : ℝ} (hr : 0 < r) (b : X) :
    ∀ᶠ n in atTop, H.point (f a) n (f b) ∈ closure (f '' V.band a r) := by
  obtain ⟨t,ht,hb⟩ := V.exists_band a b
  have he : Tendsto (fun n : ℕ => t*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul t
  filter_upwards [he.eventually (gt_mem_nhds hr)] with n hn
  exact closure_mono (image_mono (V.band_mono a hn.le))
    (V.point_band hf H a ht.le (subset_closure (mem_image_of_mem _ hb)) n)

end Volume

end
end ZilberPink.Transport
