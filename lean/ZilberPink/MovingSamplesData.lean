import ZilberPink.MovingSamplesSequence
import ZilberPink.MovingSamplesRadius
import ZilberPink.MovingSamplesWindow
import ZilberPink.PointMotionBoundary
import ZilberPink.AASRepresentative
import ZilberPink.PointMotionEscape

/-!
# Sector jet data on moving holomorphic graphs

Rows are polynomial in the graph coordinates. The flag
polynomials and the choice of separated representative are
retained so that actual comparison germs can be tested there.
-/

/-!
## Compact chart balls at a varying separated center

The model can be noncompact. At negligible radii the affine
closure meets the ball only through actual points of the base.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


variable [IrreducibleSpace X]

def chartBall (j : Fin n) (x : X) (r : ℝ) : Set M.Points :=
  {z | M.rep (M.value z) j ≠ 0 ∧ dist (M.chart j (M.value z)) (M.chart j x) ≤ r}

omit [IrreducibleSpace X] in
theorem interior_chartBall {x : X} {r : ℝ} {w : M.Points} (hw : M.rep (M.value w) j ≠ 0)
    (hd : dist (M.chart j (M.value w)) (M.chart j x) < r) :
    w ∈ interior (M.chartBall j x r) := by
  apply mem_interior_iff_mem_nhds.mpr
  have h := (M.continuousAt_chart hw).eventually (Metric.isOpen_ball.eventually_mem (Metric.mem_ball.mpr hd))
  filter_upwards [(M.isOpen_points_chart j).eventually_mem hw,h] with z hz hd
  exact ⟨hz,(Metric.mem_ball.mp hd).le⟩

theorem isCompact_chartBall {x : X} {r : ℝ} (hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0)
    (hh : ∀ v ∈ PrimeChart.locus (M.chartPrime j (whole X) hj),
      dist (M.chart j x) v ≤ r → v ∈ M.affinePiece j (whole X)) : IsCompact (M.chartBall j x r) := by
  classical
  let P := M.chartPrime j (whole X) hj
  let K := Metric.closedBall (M.chart j x) r ∩ PrimeChart.locus P
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (AffineZeroSet.locus P).isClosed
  have hv (v : K) : ∃ y, M.rep y j ≠ 0 ∧ M.chart j y = v.val := by
    obtain ⟨y,_,hy,he⟩ := hh v.val v.2.2 (by rw [dist_comm]; exact Metric.mem_closedBall.mp v.2.1)
    exact ⟨y,hy,he⟩
  choose f hf he using hv
  have hc : Continuous (M.point ∘ f) := by
    apply continuous_iff_continuousAt.mpr
    intro v U hU
    obtain ⟨W,hW,h⟩ := ((M.eventually_point_iff (f v) (· ∈ U)).mp hU).in_chart (hf v)
    change ∀ᶠ w in 𝓝 v, M.point (f w) ∈ U
    rw [he] at hW
    filter_upwards [continuous_subtype_val.continuousAt.eventually hW] with w hw
    exact h _ (hf _) ((he w).symm ▸ hw)
  have ht : M.chartBall j x r = range (M.point ∘ f) := by
    ext w
    constructor
    · rintro ⟨hw,hb⟩
      let v := M.chart j (M.value w)
      have hv : v ∈ K := ⟨Metric.mem_closedBall.mpr hb,fun p hp =>
        (M.mem_chartPrime _ _ _ _).mp hp _ (mem_univ _) hw⟩
      exact ⟨⟨v,hv⟩,congrArg M.point (eq_of_chart_eq (hf _) hw (he _))⟩
    rintro ⟨v,rfl⟩
    exact ⟨hf v,by change dist (M.chart j (f v)) _ ≤ _; rw [he]; exact Metric.mem_closedBall.mp v.2.1⟩
  letI := isCompact_iff_compactSpace.mp hK
  rw [ht]
  exact isCompact_range hc

variable {M} {b : ℕ → X} {g : ℝ}

theorem BaseSamples.compact_balls (h : M.BaseSamples L u g j Z b) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => M.chart j (b a) i)) {r : ℕ → ℝ} (hr : NegligibleNorm L u g r) :
    ∀ᶠ a in (L : Filter ℕ), IsCompact (M.chartBall j (b a) (r a)) := by
  obtain ⟨a,ha⟩ := h.mem.exists
  have hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0 := ⟨_,mem_univ _,ha.2⟩
  exact (h.ball_affinePiece hM hu hm hj hr).mono fun _ h => M.isCompact_chartBall hj h


end
end ZilberPink.Coordinates.ProjectiveModel

/-!
## Actual tangent samples from a bounded lifting on a sheet

The graph over the sampled member extends to an ambient germ
by coordinate projection. The extension only has to recover
the base coordinates on the member.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

def graph (a : ℕ) (x : X) : Vec m := G a (M.chart j x ∘ W.π)

theorem analytic_graph {a : ℕ} {x : X} (hj : M.rep x j ≠ 0)
    (hG : AnalyticAt ℂ (G a) (M.chart j x ∘ W.π)) : M.GermAnalytic (W.graph G a) x := by
  let p : Vec n →L[ℂ] Vec W.dim := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (W.π i)
  change AnalyticAt ℂ (G a) (p (M.chart j x)) at hG
  exact ⟨j,hj,G a ∘ p,hG.comp (p.analyticAt _),M.near_of_forall x fun _ => rfl⟩

structure Velocities (g : ℝ) (d : ℕ) (P : Matrix (Fin n) (Fin m) ℂ) where
  y : ℕ → X
  rows : Fin d → Fin n
  v : ℕ → Matrix (Fin m) (Fin d) ℂ
  base : M.BaseSamples L u g j Z y
  sample : Samples L u g (fun a => W.graph G a (y a)) v
  germ : ∀ᶠ a in (L : Filter ℕ), M.chart j (y a) ∘ W.π ∈ W.region a ∧
    W.f a (M.chart j (y a) ∘ W.π) = y a ∧
    dist (M.chart j (y a)) (M.chart j (b a)) ≤ sampleRadius (u a) g ∧
    ∃ B : M.ImmersedPlot (Z a) (y a) d, B.GraphBasis j (W.graph G a) P rows (v a)

variable [IrreducibleSpace X]

theorem exists_samples (hb : M.BaseSamples L u h j Z b) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))
    (hk : h < κ) (hg : κ < g) (hc : ((5*(2+m):ℕ):ℝ) ≤ g) (he : ((e+1:ℕ):ℝ) ≤ g)
    (hd : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = d) {P : Matrix (Fin n) (Fin m) ℂ}
    (hG : ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ W.region a, AnalyticAt ℂ (G a) t ∧ ‖G a t‖ ≤ graphBound (u a) e ∧
      (W.f a t ∈ (Z a : Set X) → P.mulVec (G a t) = M.chart j (W.f a t))) :
    ∃ D : W.Velocities G g d P, ∀ i, Negligible L u h (fun a => M.chart j (b a) i - M.chart j (D.y a) i) := by
  obtain ⟨R,hR,hsize⟩ := exists_sampling_extent hu hk hg
  let K := fun a => M.chartBall j (b a) (R a)
  have hK : ∀ᶠ a in (L : Filter ℕ), IsCompact (K a) ∧ M.point (b a) ∈ K a ∧
      ∀ w ∈ K a, M.rep (M.value w) j ≠ 0 ∧ M.GermAnalytic (W.graph G a) (M.value w) ∧
        (M.value w ∈ (Z a : Set X) → P.mulVec (W.graph G a (M.value w)) = M.chart j (M.value w)) ∧
        ‖W.graph G a (M.value w)‖ ≤ graphBound (u a) e ∧
        (sqLength (M.chart j (M.value w) - M.chart j (b a)) < (sampleRadius (u a) g)^2 → w ∈ interior (K a)) := by
    filter_upwards [hb.compact_balls hM hu hm hR,hb.mem,hsize,W.spec,hG] with a hc hb hr hw hf
    have hpos : 0 < sampleRadius (u a) g := Real.exp_pos _
    refine ⟨hc,⟨hb.2,by simpa using (hpos.trans hr.1).le⟩,fun w h => ?_⟩
    have ht := h.2.trans_lt hr.2
    have hv := hf _ (W.mem_region ht)
    refine ⟨h.1,W.analytic_graph G h.1 hv.1,fun hZ => ?_,hv.2.1,fun hd => ?_⟩
    · rw [hw.2.2 _ hZ h.1 ht] at hv
      exact hv.2.2 hZ
    apply M.interior_chartBall h.1
    rw [dist_eq_norm]
    exact (norm_le_of_sqLength_le hpos.le hd.le).trans_lt hr.1
  obtain ⟨y,s,v,hne,hs,hy⟩ := exists_moving_samples hu (hk.trans hg) hc he hK (hb.mem.mono fun _ h => h.1) hd
  have hmem := hy.mono fun _ h => And.intro h.1 h.2.1.1
  refine ⟨⟨y,s,v,hb.move hu (hk.trans hg).le hm hmem hne,hs,?_⟩,hne⟩
  filter_upwards [hy,hsize,W.spec] with a hy hr hw
  have ht := hy.2.1.2.trans_lt hr.2
  exact ⟨W.mem_region ht,hw.2.2 _ hy.1 hy.2.1.1 ht,by simpa only [dist_eq_norm] using hy.2.2.1,hy.2.2.2⟩

end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel

/-!
## Horizontal equations for the simultaneously selected velocities
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

def selector (idx : Fin n → Fin m) : Matrix (Fin n) (Fin m) ℂ :=
  (1 : Matrix (Fin m) (Fin m) ℂ).submatrix idx id

theorem mulVec_selector (idx : Fin n → Fin m) (v : Vec m) :
    (selector idx).mulVec v = v ∘ idx := by
  change (1 : Matrix (Fin m) (Fin m) ℂ).mulVec v ∘ idx = _
  rw [Matrix.one_mulVec]

variable {W G} {P : Matrix (Fin n) (Fin m) ℂ} (D : W.Velocities G g d P)

def Velocities.x (a : ℕ) := W.graph G a (D.y a)

theorem Velocities.left : ∀ᶠ a in (L : Filter ℕ), selector D.rows * (P * D.v a) = 1 := by
  filter_upwards [D.germ] with a ha
  obtain ⟨B,hB⟩ := ha.2.2.2
  change ((1 : Matrix (Fin n) (Fin n) ℂ) * (P * D.v a)).submatrix D.rows id = _
  rw [Matrix.one_mul,hB.one]

theorem Velocities.horizontal {l : ℕ} {A : ℕ → Matrix (Fin l) (Fin m) (JetRing m)}
    (hA : ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ W.region a, AnalyticAt ℂ (G a) t ∧
      ∀ v, ((A a).map (eval (G a t))).mulVec (fderiv ℂ (G a) t v) = 0) :
    ∀ᶠ a in (L : Filter ℕ), systemAt A D.x a * D.v a = 0 := by
  filter_upwards [D.germ,D.base.mem,hA] with a ha hy hh
  obtain ⟨B,hB⟩ := ha.2.2.2
  let p : Vec n →L[ℂ] Vec W.dim := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (W.π i)
  let q := p ∘ M.chart j ∘ B.g
  have hq : DifferentiableAt ℂ q 0 := p.differentiableAt.comp _
    (B.plot.analytic_chart (B.center.symm ▸ hy.2)).differentiableAt
  have he : q 0 = M.chart j (D.y a) ∘ W.π := by dsimp only [q, Function.comp_apply]; rw [B.center]; rfl
  obtain ⟨hG,hv⟩ := hh _ (he.symm ▸ ha.1)
  ext i k
  change (systemAt A D.x a).mulVec ((D.v a).col k) i = 0
  obtain ⟨t,ht,_⟩ := hB.lifts k
  change (D.v a).col k = fderiv ℂ (G a ∘ q) 0 t at ht
  rw [ht,fderiv_comp _ hG.differentiableAt hq,ContinuousLinearMap.comp_apply]
  change ((A a).map (eval (G a (M.chart j (D.y a) ∘ W.π)))).mulVec _ i = 0
  rw [← he,hv]
  rfl

structure Velocities.Representative (D : W.Velocities G g d P) where
  z : ℕ → Vec m
  close : ∀ i, Negligible L u g (fun a => D.x a i - z a i)
  gap : Gap L u g z
  B : BaseLocus (M := M) L u j Z D.y
  N : Locus.MaximalSystem L u z

theorem Velocities.exists_representative (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) :
    Nonempty D.Representative := by
  obtain ⟨B⟩ := D.base.exists_locus hu.2
  obtain ⟨z,N,hc,hg,_⟩ := exists_residue_prime hu D.sample.point
  exact ⟨⟨z,hc,hg,B,N⟩⟩

end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel

/-! ## Choosing samples and recording their jets -/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

structure WindowGraph (V : Variation M r) (W : M.SampleWindow I u κ j Z b) where
  m : ℕ
  l : ℕ
  e : ℕ
  G : ℕ → Vec W.dim → Vec m
  idx : Fin n ↪ Fin m
  A : ℕ → Matrix (Fin l) (Fin m) (JetRing m)
  low : LowMatrix I u A
  S : Fin r × Fin r → MvPolynomial (Fin m) ℤ
  spec : ∀ᶠ a in (I : Filter ℕ), ∀ t ∈ W.region a, AnalyticAt ℂ (G a) t ∧
    ‖G a t‖ ≤ Sampling.graphBound (u a) e ∧
    (W.f a t ∈ (Z a : Set X) → G a t ∘ idx = M.chart j (W.f a t)) ∧
    ∀ v, ((A a).map (eval (G a t))).mulVec (fderiv ℂ (G a) t v) = 0

namespace WindowGraph

variable {V} {W : M.SampleWindow I u κ j Z b} (H : V.WindowGraph W) {h : ℝ} {d : ℕ}

abbrev Velocities (g : ℝ) (d : ℕ) := W.Velocities H.G g d (selector H.idx)

theorem exists_samples (hb : M.BaseSamples I u h j Z b) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop) (hm : ∀ i, Moderate I u h (fun a => M.chart j (b a) i))
    (hk : h < κ) (hg : κ < g) (hc : ((5*(2+H.m):ℕ):ℝ) ≤ g) (he : ((H.e+1:ℕ):ℝ) ≤ g)
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d) :
    ∃ D : H.Velocities g d, ∀ i, Negligible I u h (fun a => M.chart j (b a) i - M.chart j (D.y a) i) := by
  apply W.exists_samples H.G hb hM hu hm hk hg hc he hd
  filter_upwards [H.spec] with a h t ht
  rw [mulVec_selector]
  exact ⟨(h _ ht).1,(h _ ht).2.1,(h _ ht).2.2.1⟩

def data (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d)
    (D : H.Velocities g d) (T : D.Representative) : V.SectorJetData I u g Z where
  k := d
  dim := hd
  m := H.m
  b := H.l
  s := n
  x := D.x
  z := T.z
  v := D.v
  sample := D.sample
  close := T.close
  gap := T.gap
  j := j
  idx := H.idx
  y := D.y
  base := D.base
  coords := by
    filter_upwards [D.germ,D.base.mem,H.spec] with a ha hy h
    have he := (h _ ha.1).2.2.1
    rw [ha.2.1] at he
    exact (he hy.1).symm
  B := T.B
  N := T.N
  P := fun _ => selector H.idx
  Q := fun _ => selector D.rows
  projection := fun _ _ => moderate_const hu _
  inverse := fun _ _ => moderate_const hu _
  left := D.left
  A := H.A
  low := H.low
  horizontal := D.horizontal (H.spec.mono fun a h t ht => ⟨(h _ ht).1,(h _ ht).2.2.2⟩)
  S := H.S

end WindowGraph
end
end ZilberPink.Coordinates.Variation
