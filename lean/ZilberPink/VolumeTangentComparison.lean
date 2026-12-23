import ZilberPink.VolumeGridEnds
import ZilberPink.VolumeApproximate
import ZilberPink.MidpointChoice
import ZilberPink.MidpointDyadic
import ZilberPink.TangentLimit

/-!
# Actual endpoint distance dominates the ideal tangent distance
-/

/-!
## Order bounds for the grid approximating a radial midpoint
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b : X) {r : ℝ}

def band (r : ℝ) := Icc (V.sh (-r) a) (V.sh r a)

theorem mem_band : b ∈ V.band a r ↔ a ≤ V.sh r b ∧ b ≤ V.sh r a := by
  unfold band
  rw [mem_Icc,← (V.sh r).le_iff_le (x := V.sh (-r) a) (y := b),V.add,add_neg_cancel,V.zero]

theorem band_mono : Monotone (V.band a) := fun _ _ h =>
  Icc_subset_Icc (V.order a (neg_le_neg h)) (V.order a h)

theorem exists_band : ∃ r : ℝ, 0 < r ∧ b ∈ V.band a r := by
  obtain ⟨x,hx⟩ := V.cover a b
  obtain ⟨y,hy⟩ := V.cover b a
  refine ⟨|x|+|y|+1,by positivity,(V.mem_band a b).mpr ⟨hx.trans (V.order b ?_),hy.trans (V.order a ?_)⟩⟩ <;>
    linarith only [abs_nonneg x,abs_nonneg y,le_abs_self x,le_abs_self y]

theorem grid_odd_lower (ha : a ≤ V.sh (2*r) b) (h : ℝ) (n : ℕ) :
    V.sh (-r) a ≤ V.grid a b (-r-h) h (2*n+1) := by
  induction n with
  | zero =>
    change V.sh (-r) a ≤ V.pairMeet a b (-r-h+h)
    rw [sub_add_cancel,V.pairMeet_lower a b ha le_rfl]
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,grid]
    exact ih.trans le_sup_left

theorem grid_band (hb : b ∈ V.band a (2*r)) {h : ℝ} (hh : 0 ≤ h)
    (n : ℕ) (hn : ((2*n:ℕ):ℝ)*h=2*r) : V.grid a b (-r-h) h (2*n+1) ∈ V.band a r := by
  refine ⟨V.grid_odd_lower a b ((V.mem_band a b).mp hb).1 h n,?_⟩
  have he := (V.grid_bounds a b (l := -r-h) hh (2*n+1)).2
  rw [show -r-h+(2*n+1:ℕ)*h=r by rw [Nat.cast_add,Nat.cast_one,add_mul,hn]; ring] at he
  exact he

end Volume

end
end ZilberPink.Transport

/-!
## Agreement on short rays determines the tangent distance
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

open Transport
namespace HasMidpoints

variable {X : Type} [MetricSpace X] (H : HasMidpoints X) (a : X)

variable {f g : X → X} (hf : Isometry f) (hg : Isometry g) (he : f a = a) (he' : g a = a)
include hf hg he he'

/-- The cutoff for radial agreement may depend on the test point. -/
theorem log_equal_of_dense {T : Type*} {u : T → X} (hd : DenseRange u)
    (h : ∀ x, ∀ᶠ n in atTop, f (H.point a n (u x)) = g (H.point a n (u x))) (y : X) :
    dist (H.logPoint a (f y)) (H.logPoint a (g y)) = 0 := by
  have hc : Continuous (fun y => dist (H.logPoint a (f y)) (H.logPoint a (g y))) :=
    ((H.continuous_logPoint a).comp hf.continuous).dist ((H.continuous_logPoint a).comp hg.continuous)
  refine hd.induction_on (p := fun i => dist (H.logPoint a (f i)) (H.logPoint a (g i)) = 0)
    y (isClosed_eq hc continuous_const) ?_
  intro x
  apply tendsto_nhds_unique (H.log_converges a (f (u x)) (g (u x)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h x] with n hn
  rw [radial,← H.point_map a hf he,← H.point_map a hg he',hn,dist_self,mul_zero]

end HasMidpoints
end
end ZilberPink.Trace.Rectangle

/-!
## Arbitrarily small midpoint defects inside a band of half the width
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

include hf in
theorem band_approx (a b : X) {R : ℝ} (hR : 0 ≤ R) (hB : b ∈ V.band a (2*R))
    {ε : ℝ} (hε : 0 < ε) : ∃ c ∈ V.band a R, penalty (f a) (f b) (f c) < ε := by
  let h (n : ℕ) := R/n
  have ht : Tendsto h atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => 4*(h n*(V.v b-V.v a+2*R)+(h n)^2)) atTop (𝓝 0) := by
    simpa using (((ht.mul_const (V.v b-V.v a+2*R)).add (ht.pow 2)).const_mul 4)
  obtain ⟨n,hn,hv⟩ := ((eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds hε))).exists
  have hh : 0 ≤ h n := by unfold h; positivity
  have hn' : ((2*n:ℕ):ℝ)*h n = 2*R := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,show (n:ℝ)*h n = R from mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  obtain ⟨ha,hb⟩ := (V.mem_band a b).mp hB
  let m := V.grid a b (-R-h n) (h n)
  refine ⟨m (2*n+1),V.grid_band a b hB hh n hn',?_⟩
  have h₁ := V.grid_estimate a b a ha hb hh (2*n) hn'
  have h₂ := V.grid_estimate a b b ha hb hh (2*n) hn'
  have hp := penalty_nonneg (f a) (f b) (f (m (2*n)))
  rw [V.E_self,V.E_symm b a] at h₁
  rw [V.E_self] at h₂
  simp only [penalty,hf,m] at hp ⊢
  rw [V.E_symm a,V.E_symm b] at hp ⊢
  linarith only [h₁,h₂,hp,hv]

end Volume

end
end ZilberPink.Transport

/-!
## Shrinking a closed shift band by the radial midpoint map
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

/-!
## Isometries agreeing on a shift band have the same action on radial tangent vectors
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open Trace.Rectangle
variable {Y : Type} [MetricSpace Y] {u : X → Y} (hd : DenseRange u)
  (hu : ∀ a b, dist (u a) (u b)^2 = V.E a b)
  (H : HasMidpoints Y) (a : X) {f g : Y → Y} (hf : Isometry f) (hg : Isometry g)
  (ha : f (u a) = u a) (hb : g (u a) = u a)
include hd hu hf hg ha hb

theorem tangent_agree {r : ℝ} (hr : 0 < r) (he : ∀ x ∈ V.band a r, f (u x) = g (u x)) (y : Y) :
    dist (H.logPoint (u a) (f y)) (H.logPoint (u a) (g y)) = 0 := by
  refine H.log_equal_of_dense (u a) hf hg ha hb hd ?_ y
  intro x
  filter_upwards [V.eventually_point_band hu H a hr x] with n hn
  exact closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact he z hz)
    (isClosed_eq hf.continuous hg.continuous) hn

end Volume

end
end ZilberPink.Transport

/-! ## Comparison with endpoint distance -/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open Trace.Rectangle
variable {Y : Type} [MetricSpace Y] {u : X → Y} (hd : DenseRange u)
  (hu : ∀ a b, dist (u a) (u b)^2 = V.E a b) (H : HasMidpoints Y) (a : X)

/-- The band is stated at a fixed level. A comparison of two gates
    uses independent choices of its width. -/
structure GatePair (f g : Y → Y) : Prop where
  actual : Isometry f
  ideal : Isometry g
  base : g (u a) = u a
  band : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ V.band a r, f (u x) = g (u x)

variable {f g f' g' : Y → Y}
include hd hu

theorem GatePair.equal {a : X} (h : V.GatePair (u := u) a f g) (x : Y) :
    dist (H.logPoint (u a) (f x)) (H.logPoint (u a) (g x)) = 0 := by
  obtain ⟨r,hr,he⟩ := h.band
  have hm : a ∈ V.band a r := by
    have ht : a ≤ V.sh r a := (V.zero a).symm.le.trans (V.order a hr.le)
    exact (V.mem_band a a).mpr ⟨ht,ht⟩
  exact V.tangent_agree hd hu H a h.actual h.ideal ((he a hm).trans h.base) h.base hr he x

theorem ideal_le_actual (h : V.GatePair (u := u) a f g) (h' : V.GatePair (u := u) a f' g') (x y : Y) :
    dist (H.logPoint (u a) (g x)) (H.logPoint (u a) (g' y)) ≤ dist (f x) (f' y) := by
  have hs := dist_triangle (H.logPoint (u a) (g x)) (H.logPoint (u a) (f x)) (H.logPoint (u a) (g' y))
  have ht := dist_triangle (H.logPoint (u a) (f x)) (H.logPoint (u a) (f' y)) (H.logPoint (u a) (g' y))
  rw [dist_comm (H.logPoint (u a) (g x)) (H.logPoint (u a) (f x)),h.equal V hd hu H x] at hs
  rw [h'.equal V hd hu H y] at ht
  linarith only [hs,ht,H.log_dist (u a) (f x) (f' y)]

end Volume

end
end ZilberPink.Transport
