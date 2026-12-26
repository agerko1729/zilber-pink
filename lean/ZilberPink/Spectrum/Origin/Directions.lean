import ZilberPink.Spectrum.Presentations.Segments
import ZilberPink.VolumeTangentComparison

/-!
# Agreement of row actions in radial directions

For each bounded presentation, repeated halving towards the anchor
eventually enters the closure of any prescribed positive shift band.
Dyadic rescaling preserves the bound on the error from approximating
a point of the completion by a bounded presentation. See §H3b of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
open Trace.Rectangle Filter UniformSpace
open scoped Topology
noncomputable section
variable {α X : Type*} {L : Ultrafilter α} [Lattice X] (T : Shifted L X) (O : X)
local notation "H" => T.midpoints O
local notation "a" => T.includePoint O (T.anchor O)

/-- The ordinary limit of the rescaled radial distances. -/
def tangentDist (x y : T.Complete O) := ⨅ n, (H).radial a x y n

theorem tangentDist_limit (x y : T.Complete O) :
    Tendsto ((H).radial a x y) atTop (𝓝 (T.tangentDist O x y)) :=
  tendsto_atTop_ciInf ((H).radial_anti a x y) ⟨0,by
    rintro _ ⟨n,rfl⟩
    exact mul_nonneg (by positivity) dist_nonneg⟩

theorem tangentDist_le (x y : T.Complete O) : T.tangentDist O x y ≤ dist x y :=
  le_of_tendsto' (T.tangentDist_limit O x y) ((H).radial_le a x y)

/-- The distance of the actual endpoints bounds the tangent distance
of the ideal endpoints if their respective directions agree. -/
theorem tangent_le_actual {x x' y y' : T.Complete O}
    (hx : T.tangentDist O x x' = 0) (hy : T.tangentDist O y y' = 0) :
    T.tangentDist O x' y' ≤ dist x y := by
  have ht := ((T.tangentDist_limit O x x').add (T.tangentDist_limit O x y)).add
    (T.tangentDist_limit O y y')
  rw [hx,hy,zero_add,add_zero] at ht
  refine le_trans (le_of_tendsto_of_tendsto' (T.tangentDist_limit O x' y') ht fun n => ?_)
    (T.tangentDist_le O x y)
  unfold HasMidpoints.radial
  rw [← mul_add,← mul_add,dist_comm ((H).point a n x) ((H).point a n x')]
  exact mul_le_mul_of_nonneg_left (dist_triangle4 _ _ _ _) (by positivity)

variable {f g : T.Complete O → T.Complete O} {r : ℝ}

theorem directions_agree (hf : Isometry f) (hg : Isometry g) (hr : 0 < r)
    (he : ∀ b : T.Bounded O, T.sh (-r) O ≤ b.val → b.val ≤ T.sh r O →
      f (T.includePoint O b) = g (T.includePoint O b)) (x : T.Complete O) :
    Tendsto (fun n => (2:ℝ)^n * dist (f ((H).point a n x)) (g ((H).point a n x))) atTop (𝓝 0) := by
  letI := (T.volume O).metric
  have hd : DenseRange (T.includePoint O) := Completion.denseRange_coe
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hb⟩ := hd.exists_dist_lt x (half_pos hε)
  filter_upwards [(T.volume O).eventually_point_band (dist_include (T:=T) (O:=O)) H (T.anchor O) hr b] with n hn
  let u := (H).point a n x
  let v := (H).point a n (T.includePoint O b)
  have hv : f v = g v :=
    closure_minimal (by rintro _ ⟨y,hy,rfl⟩; exact he y hy.1 hy.2)
      (isClosed_eq hf.continuous hg.continuous) hn
  have h : dist (f u) (g u) ≤ dist u v + dist u v := by
    refine (dist_triangle (f u) (f v) (g u)).trans_eq ?_
    rw [hf.dist_eq,hv,hg.dist_eq,dist_comm v u]
  have hl : (2:ℝ)^n * dist u v ≤ dist x (T.includePoint O b) := (H).radial_le a x _ n
  change dist ((2:ℝ)^n * dist (f u) (g u)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  linarith only [hl,hb,mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^n by positivity)]

theorem tangentDist_agree (hf : Isometry f) (hg : Isometry g) (hr : 0 < r) (ha : g a = a)
    (he : ∀ b : T.Bounded O, T.sh (-r) O ≤ b.val → b.val ≤ T.sh r O →
      f (T.includePoint O b) = g (T.includePoint O b)) (x : T.Complete O) :
    T.tangentDist O (f x) (g x) = 0 := by
  have hb : f a = a := (he (T.anchor O) ((T.order O (neg_nonpos.mpr hr.le)).trans (T.zero O).le)
    ((T.zero O).ge.trans (T.order O hr.le))).trans ha
  refine tendsto_nhds_unique (T.tangentDist_limit O (f x) (g x)) ?_
  simpa only [HasMidpoints.radial,(H).point_map a hf hb,(H).point_map a hg ha] using
    T.directions_agree O hf hg hr he x

theorem directions_fixed (hf : Isometry f) (hr : 0 < r)
    (he : ∀ b : T.Bounded O, T.sh (-r) O ≤ b.val → b.val ≤ T.sh r O →
      f (T.includePoint O b) = T.includePoint O b) (x : T.Complete O) :
    T.tangentDist O (f x) x = 0 :=
  T.tangentDist_agree O hf isometry_id hr rfl he x

/-- In the universe of the rescaled metric family this agrees
with the distance between its logarithmic images. -/
theorem tangentDist_logPoint {Y : Type} [Lattice Y] (U : Shifted L Y) (P : Y)
    (x y : U.Complete P) :
    U.tangentDist P x y = dist ((U.midpoints P).logPoint (U.includePoint P (U.anchor P)) x)
      ((U.midpoints P).logPoint (U.includePoint P (U.anchor P)) y) :=
  tendsto_nhds_unique (U.tangentDist_limit P x y) ((U.midpoints P).log_converges _ x y)

end
end ZilberPink.Spectrum.Presentation.Shifted
