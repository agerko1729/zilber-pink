import ZilberPink.ACKDisk
import ZilberPink.ADCHorizontal
import ZilberPink.PeriodBounds.DiskEstimate
import ZilberPink.PeriodBounds.FlagEquation
import ZilberPink.PeriodBounds.PeriodSpan

/-!
# A Wronskian for the span of the period flag

Flat changes of marking restrict to isomorphisms of the analytic spans.
A single list of derivative words works generically across the base.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter Matrix Wronskian
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {d r : ℕ}
  {G : B.M.CoverProjection d} {V : Variation G.sourceModel.M r}

abbrev PeriodSpan (G : B.M.CoverProjection d) (V : Variation G.sourceModel.M r) :=
  SpanGerm G V (FlagLine.rep V.label) (FlagLine.period G V)

namespace SpanGerm
variable (W : PeriodSpan G V)

def v (x : G.sourceModel.X) (u : Vec d) : Vec W.m := W.R x (FlagLine.period G V x u)

theorem analytic_v (x : G.sourceModel.X) : AnalyticAt ℂ (W.v x) 0 :=
  ((W.R x).toContinuousLinearMap.analyticAt _).comp (FlagLine.analytic_period G V x)

theorem v_ne (x : G.sourceModel.X) : W.v x 0 ≠ 0 := by
  intro hz
  have h : W.I x (W.v x 0) = _ := (W.recover x).self_of_nhds
  rw [hz, map_zero] at h
  exact FlagLine.period_ne G V x h.symm

theorem injective (x : G.sourceModel.X) : Function.Injective (W.I x) :=
  (show Function.LeftInverse (W.R x) (W.I x) from fun u => DFunLike.congr_fun (W.left x) u).injective

def change (x y : G.sourceModel.X) (hy : y ∈ V.patch x) : Mat W.m :=
  LinearMap.toMatrix' ((W.R x).comp ((FlagLine.rep V.label (V.transition hy (V.covers y)).l).mulVecLin.comp (W.I y)))

theorem change_unit (x : G.sourceModel.X) :
    G.sourceModel.M.Near x (fun y => ∀ hy : y ∈ V.patch x, (W.change x y hy).det ≠ 0) := by
  refine (W.overlap x).mono fun y h hy => isUnit_iff_ne_zero.mp
    ((isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp ?_))
  intro u
  have hu := LinearMap.mem_range_self (W.I x) u
  rw [← h hy] at hu
  obtain ⟨_, ⟨w, rfl⟩, he⟩ := hu
  refine ⟨w, ?_⟩
  rw [change, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply, he]
  exact DFunLike.congr_fun (W.left x) u

end SpanGerm

def offset (G : B.M.CoverProjection d) (x y : G.sourceModel.X) : Vec d :=
  projection G y - projection G x

structure JetFrame (W : PeriodSpan G V) where
  J : Words (Vec d) W.m
  col : Fin W.m
  empty : J col = []
  exists_good : ∃ x, delta (W.v x) J 0 ≠ 0
  minimal : ∀ x, Minimal (W.v x) J 0

theorem SpanGerm.exists_frame (W : PeriodSpan G V) : Nonempty (JetFrame W) := by
  obtain ⟨x, _⟩ := (whole G.sourceModel.X).isIrreducible.1
  obtain ⟨K, hK⟩ := exists_delta (W.analytic_v x) (W.full x)
  obtain ⟨J, i, he, hn, hm⟩ := choose_words W.v W.v_ne ⟨x, K, hK⟩
  exact ⟨⟨J, i, he, hn, hm⟩⟩

theorem SpanGerm.v_change (W : PeriodSpan G V) (x : G.sourceModel.X) :
    G.sourceModel.M.Near x (fun y => ∀ hy : y ∈ V.patch x,
      let b := offset G x y
      ∃ c : Vec d → ℂ, AnalyticAt ℂ c b ∧ c b ≠ 0 ∧
        W.v x =ᶠ[𝓝 b] fun u => c u • act (W.change x y hy) (W.v y (shift (-b) 1 u))) := by
  refine (FlagLine.period_overlap G V x).mono fun y h hy => ?_
  let b := offset G x y
  obtain ⟨c, hc, hn, he⟩ := h hy
  let f := shift (-b) 1
  have hf := analytic_shift (-b) 1 b
  have h₀ : f b = 0 := by simp [f, shift]
  have ht : Tendsto f (𝓝 b) (𝓝 0) := h₀ ▸ hf.continuousAt.tendsto
  refine ⟨c ∘ f, hc.comp_of_eq hf h₀, (by change c (f b) ≠ 0; rwa [h₀]), ?_⟩
  filter_upwards [ht.eventually he, ht.eventually (W.recover y)] with u hu hr
  have hv : projection G y - projection G x + f u = u := by
    change b + (-b + (1:ℂ) • u) = u
    simp
  rw [hv] at hu
  change W.R x (FlagLine.period G V x u) =
    c (f u) • (W.change x y hy).mulVec (W.R y (FlagLine.period G V y (f u)))
  rw [SpanGerm.change, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply, hr, hu, map_smul]
  rfl

namespace JetFrame
variable {W : PeriodSpan G V} (D : JetFrame W)

def bad : Set G.sourceModel.X := {x | delta (W.v x) D.J 0 = 0}

theorem compare (x : G.sourceModel.X) :
    G.sourceModel.M.Near x (fun y => Minimal (W.v x) D.J (offset G x y) ∧
      (y ∈ D.bad ↔ delta (W.v x) D.J (offset G x y) = 0)) := by
  refine ((W.v_change x).and ((W.change_unit x).and (V.openPatch _ _ (V.covers x)))).mono fun y h => ?_
  let b := offset G x y
  have h₀ : shift (-b) 1 b = 0 := by simp [shift]
  obtain ⟨c, hc, hn, he⟩ := h.1 h.2.2
  have hA := h.2.1 h.2.2
  have hv := h₀.symm ▸ W.analytic_v y
  have hj := h₀.symm ▸ D.minimal y
  refine ⟨minimal_change hv hc he hj, ?_⟩
  rw [delta_change hv hc he hj, h₀, dilation_one, det_one, mul_one]
  change c b ≠ 0 at hn
  simp only [mul_eq_zero, pow_ne_zero _ hn, hA, false_or]
  rfl

theorem near_minimal (x : G.sourceModel.X) : ∀ᶠ u in 𝓝 0, Minimal (W.v x) D.J u := by
  have h := (localCoord_plot G x).eventually_of_near ((localCoord_zero G x).symm ▸ D.compare x)
  filter_upwards [h, projection_localCoord G x] with u hu he
  simpa only [localCoord_zero, offset, he, add_sub_cancel_left] using hu.1

def T (x : G.sourceModel.X) := basisFrame (W.v x) D.J 0

def coef (a : Vec d) (x : G.sourceModel.X) := connection (W.v x) D.J a 0

theorem unit {x : G.sourceModel.X} (hx : x ∉ D.bad) : (D.T x).det ≠ 0 := by
  rw [T, det_basis W.pos (W.analytic_v x) hx (D.minimal x)]
  exact hx

theorem column (x : G.sourceModel.X) : (D.T x).col D.col = W.v x 0 := by
  ext i
  change jet _ (W.v x) (D.J D.col) 0 i = _
  rw [D.empty, jet]

/-- The frame changes by a scalar after flat identification, while
its corrected connection is unchanged. -/
theorem overlap (x : G.sourceModel.X) :
    G.sourceModel.M.Near x (fun y => y ∉ D.bad → ∀ hy : y ∈ V.patch x,
      (∃ a : ℂ, a ≠ 0 ∧ basisFrame (W.v x) D.J (offset G x y) = a • (W.change x y hy * D.T y)) ∧
      ∀ a, connection (W.v x) D.J a (offset G x y) = D.coef a y) := by
  refine ((W.v_change x).and (D.compare x)).mono fun y h hn hy => ?_
  let b := offset G x y
  have h₀ : shift (-b) 1 b = 0 := by simp [shift]
  obtain ⟨c, hc, hcn, he⟩ := h.1 hy
  have hv : AnalyticAt ℂ (W.v y) (shift (-b) 1 b) := by rw [h₀]; exact W.analytic_v y
  have hj : ∀ᶠ t in 𝓝 (shift (-b) 1 b), Minimal (W.v y) D.J t := by rw [h₀]; exact D.near_minimal y
  have hn' : delta (W.v x) D.J b ≠ 0 := mt h.2.2.mpr hn
  refine ⟨⟨c b, hcn, ?_⟩, fun a => ?_⟩
  · simpa only [h₀, dilation_one, mul_one, T] using (basis_change W.pos hv hc he hj hn').eq_of_nhds
  · simpa only [h₀, dilation_one, one_mul, mul_one, one_smul, coef] using
      connection_change W.pos hv hc he hj hn' a

end JetFrame

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Meromorphic disk tests for the Wronskian of a period map -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter Matrix Wronskian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {d r : ℕ} {G : B.M.CoverProjection d}
  {V : Variation G.sourceModel.M r} {W : PeriodSpan G V} (D : JetFrame W)

namespace JetFrame

/-- One may meet the degeneracy locus all along the disk. Otherwise
the determinant is eventually nonzero and the equations are meromorphic. -/
theorem disk {b : ℂ → G.sourceModel.X}
    (hb : ∀ᶠ t in 𝓝[≠] (0 : ℂ), G.sourceModel.M.HolomorphicCurveAt b t)
    (hm : G.sourceModel.M.MeromorphicCurveAt b 0) :
    (∀ᶠ t in 𝓝[≠] (0 : ℂ), b t ∈ D.bad) ∨
    (∀ᶠ t in 𝓝[≠] (0 : ℂ), b t ∉ D.bad) ∧
      ∀ a i j, MeromorphicAt (fun t => D.coef a (b t) i j) 0 := by
  obtain ⟨R, k, N, F, hR, hk, hF, he⟩ := FlagLine.period_disk G V hb hm
  let f := powerDisk 0 R k
  let p := fun t => f t ^ N
  let v := fun t => W.v (b (f t))
  have hp : AnalyticAt ℂ p 0 := (analytic_powerDisk 0 R k 0).pow N
  have hp' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    exact pow_ne_zero _ (by simp [f, powerDisk, hR.ne', ht])
  have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Matches v F p t := by
    filter_upwards [he] with t ht
    let x := b (f t)
    obtain ⟨A, hA, c, hc, hn, he⟩ := ht
    have hI := mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA))
    refine ⟨A.mulVecLin.comp (W.I x), c, hI.comp (W.injective x), hc, hn, ?_⟩
    have hs : Tendsto (fun u : Vec d => p t • u) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_smul (p t)).tendsto (0 : Vec d)
    filter_upwards [he, hs.eventually (W.recover x)] with u hu hr
    change F (t,u) = c u • A.mulVec (W.I x (W.R x (FlagLine.period G V x (p t • u))))
    rwa [hr]
  have descend (P : ℂ → Prop) (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), P (f t)) : ∀ᶠ t in 𝓝[≠] (0:ℂ), P t := by
    filter_upwards [eventually_powerDisk_image (p := 0) hR hk h] with t ht
    obtain ⟨z, hz, _, _, rfl⟩ := ht
    exact hz
  by_cases hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), delta (v t) D.J 0 = 0
  · exact Or.inl (descend (fun t => b t ∈ D.bad) hn)
  obtain ⟨hgood, hmer⟩ := disk_estimate W.pos hF (fun _ => W.analytic_v _)
    (fun _ => D.near_minimal _) hp hp' h (not_eventually.mp hn)
  exact Or.inr ⟨descend (fun t => b t ∉ D.bad) hgood,
    fun a i j => meromorphicAt_of_powerDisk hR hk (hmer a i j)⟩

end JetFrame

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Normalizing a Wronskian frame near a nonsingular center -/

namespace ZilberPink.Coordinates.Wronskian

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {d m : ℕ} (v : Vec d → Vec m) (J : Words (Vec d) m)

/-- The ratio is near one, where the principal branch of the logarithm is analytic. -/
def factor (b : Vec d) : ℂ :=
  Complex.exp (-Complex.log (delta v J b / delta v J 0) / (m : ℂ))

def normalized (b : Vec d) : Mat m :=
  factor v J b • ((basisFrame v J 0)⁻¹ * basisFrame v J b)

variable {v J}

private theorem derivative_factor {b : Vec d} (hm : 0 < m) (hv : AnalyticAt ℂ v b)
    (hn : delta v J 0 ≠ 0) (hs : delta v J b / delta v J 0 ∈ Complex.slitPlane) (a : Vec d) :
    partialD a (factor v J) b = factor v J b * potential v J a b := by
  let z := delta v J b
  let q := delta v J 0
  have hz : z ≠ 0 := fun e => Complex.slitPlane_ne_zero hs (div_eq_zero_iff.mpr (Or.inl e))
  have ht := (((((hasDerivAt_id z).div_const q).clog hs).neg.div_const (m : ℂ)).cexp)
  have h := DFunLike.congr_fun (ht.comp_hasFDerivAt b (analytic_delta hv J).differentiableAt.hasFDerivAt).fderiv a
  change partialD a (factor v J) b = _ at h
  rw [h]
  change (factor v J b * (-(1 / q / (z / q)) / (m : ℂ))) * partialD a (delta v J) b =
    factor v J b * (-partialD a (delta v J) b / ((m : ℂ) * z))
  field_simp [show q ≠ 0 from hn, hz, Nat.cast_ne_zero.mpr hm.ne']

theorem normalized_equation (hm : 0 < m) (hv : AnalyticAt ℂ v 0)
    (hn : delta v J 0 ≠ 0) (hj : Minimal v J 0) :
    AnalyticAt ℂ (normalized v J) 0 ∧ ∀ᶠ b in 𝓝 0, ∀ a,
      partialD a (normalized v J) b = normalized v J b * connection v J a b := by
  let X := basisFrame v J
  let L := (LinearMap.mulLeft ℂ (X 0)⁻¹).toContinuousLinearMap
  have hx : AnalyticAt ℂ X 0 := analytic_frame hv (regular_potential hm hv hn) J
  have hu : (X 0).det ≠ 0 := by rwa [show (X 0).det = _ from det_basis hm hv hn hj]
  have hd : AnalyticAt ℂ (fun b => delta v J b / delta v J 0) 0 := (analytic_delta hv J).div analyticAt_const hn
  have hs : delta v J 0 / delta v J 0 ∈ Complex.slitPlane := by simp [hn]
  have hc : AnalyticAt ℂ (factor v J) 0 :=
    ((hd.clog hs).neg.div analyticAt_const (Nat.cast_ne_zero.mpr hm.ne')).cexp
  refine ⟨hc.smul ((L.analyticAt _).comp hx), ?_⟩
  filter_upwards [hv.eventually_analyticAt, hx.eventually_analyticAt, hc.eventually_analyticAt,
    (det_analytic hx).continuousAt.eventually_ne hu,
    hd.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hs)] with b hv hx hc hu hs a
  have h := step_mul (ω := 0) hc ((L.analyticAt _).comp hx) a
  simp only [step, Pi.zero_apply, zero_smul, add_zero, derivative_factor hm hv hn hs] at h
  have hL : partialD a (L ∘ X) b = L (partialD a X b) :=
    DFunLike.congr_fun (L.hasFDerivAt.comp b hx.differentiableAt.hasFDerivAt).fderiv a
  change partialD a (normalized v J) b = factor v J b • partialD a (L ∘ X) b +
    (factor v J b * potential v J a b) • L (X b) at h
  rw [h, hL]
  have he : X b * connection v J a b = step (potential v J) a X b := by
    change X b * ((X b)⁻¹ * _) = _
    rw [← mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu), one_mul]
  change _ = (factor v J b • ((X 0)⁻¹ * X b)) * connection v J a b
  rw [smul_mul_assoc, mul_assoc, he]
  change _ = factor v J b • L (step (potential v J) a X b)
  simp only [step, map_add, map_smul, smul_add, smul_smul]

end
end ZilberPink.Coordinates.Wronskian

/-!
## The algebraic equation on the nonvanishing Wronskian open

The same Wronskian works in every flat marking. Its vanishing locus is
algebraic, and the normalized local frames solve one Pfaffian equation
with regular coefficients on the complement.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.JetFrame

open Set Filter Matrix Wronskian
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {d r : ℕ} {G : B.M.CoverProjection d}
  {V : Variation G.sourceModel.M r} {W : PeriodSpan G V} (D : JetFrame W)

theorem closed_bad : IsClosed D.bad := by
  refine closed_of_projection_disks G (fun x =>
    ⟨_, analytic_delta (W.analytic_v x) D.J, (D.compare x).mono fun _ h => h.2⟩) ?_
  exact fun b hb hm => (D.disk hb hm).imp_right And.left

local instance : IrreducibleSpace ↥(D.badᶜ) :=
  G.sourceModel.irreducible_openPart D.closed_bad.isOpen_compl D.exists_good

abbrev base : ModelObj := G.sourceModel.openPart D.closed_bad.isOpen_compl

theorem regular : D.base.M.RegularInCharts G.sourceModel.M Subtype.val :=
  (G.sourceModel.M.sameCoordinates_restrictOpen D.closed_bad.isOpen_compl).regular

theorem scalar_coef (a : Vec d) (i j : Fin W.m) :
    Scalar D.base (fun y => D.coef a y.val i j) := by
  apply (scalar_iff_projection_disks G D.closed_bad.isOpen_compl (f := fun x => D.coef a x i j) ?_).mpr
  · intro b hb hm hn
    rcases D.disk hb hm with h | h
    · obtain ⟨t, ht, ht'⟩ := (h.and hn).exists
      exact (ht' ht).elim
    · exact h.2 a i j
  intro x hx
  have h := analytic_connection W.pos (W.analytic_v x) hx (D.minimal x) a
  refine ⟨_, analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i) j, ?_⟩
  have hu := G.sourceModel.M.near_of_isOpen D.closed_bad.isOpen_compl hx
  refine ((D.overlap x).and (hu.and (V.openPatch _ _ (V.covers x)))).mono fun y hy => ?_
  exact congrArg (fun A : Mat W.m => A i j) ((hy.1 hy.2.1 hy.2.2).2 a).symm

/-- This expression is used as a germ at the first argument. -/
def F (x y : D.base.X) : Mat W.m :=
  normalized (W.v x.val) D.J (offset G x.val y.val)

theorem origin (x : D.base.X) : D.F x x = 1 := by
  have hn : delta (W.v x.val) D.J 0 ≠ 0 := x.property
  simp only [F, offset, sub_self, normalized, factor, div_self hn, Complex.log_one, neg_zero, zero_div,
    Complex.exp_zero, one_smul]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.unit x.property))

theorem relative_frame (x : D.base.X) :
    D.base.M.Near x (fun y => ∀ hy : y.val ∈ V.patch x.val, ∃ a : ℂ, a ≠ 0 ∧
      D.F x y = a • ((D.T x.val)⁻¹ * W.change x.val y.val hy * D.T y.val)) := by
  refine (D.regular.preimage_near (D.overlap x.val)).mono fun y h hy => ?_
  obtain ⟨c, hc, he⟩ := (h y.property hy).1
  refine ⟨factor (W.v x.val) D.J (offset G x.val y.val) * c, mul_ne_zero (Complex.exp_ne_zero _) hc, ?_⟩
  rw [F, normalized, he, mul_smul_comm, smul_smul, mul_assoc]
  rfl

theorem pfaffian : Pfaffian D.base D.F (fun i y => projection G y.val i)
    (fun y i => D.coef (Pi.basisFun ℂ (Fin d) i) y.val) := by
  refine ⟨D.origin, scalar_projection_open G D.closed_bad.isOpen_compl, fun j => D.scalar_coef _, ?_⟩
  intro e g hg
  let x := (g 0).val
  let q := fun t => projection G (g t).val
  let b := fun t => q t - q 0
  let U := normalized (W.v x) D.J
  have hp := D.regular.preservesPlots hg
  have hq : AnalyticAt ℂ q 0 := analytic_projection G (hp.analytic_chart (G.coord_ne _ x.property))
  have hb : AnalyticAt ℂ b 0 := hq.sub analyticAt_const
  have h₀ : b 0 = 0 := sub_self _
  have ht : Tendsto b (𝓝 0) (𝓝 0) := h₀ ▸ hb.continuousAt.tendsto
  obtain ⟨ha, he⟩ := normalized_equation W.pos (W.analytic_v x) (g 0).property (D.minimal x)
  refine ⟨ha.comp_of_eq hb h₀, ?_⟩
  have ho := hp.eventually_of_near ((D.overlap x).and (V.openPatch _ _ (V.covers x)))
  filter_upwards [hq.eventually_analyticAt, ht.eventually ha.eventually_analyticAt, ht.eventually he, ho]
    with t hq ha he ho v
  have hstep (a) : fderiv ℂ U (b t) a = U (b t) * D.coef a (g t).val :=
    (he a).trans (congrArg (U (b t) * ·) ((ho.1 (g t).property ho.2).2 a))
  have hd : HasFDerivAt b (fderiv ℂ q t) t := hq.differentiableAt.hasFDerivAt.sub_const (q 0)
  have hcol (i : Fin d) : fderiv ℂ (fun s => q s i) t v = fderiv ℂ q t v i := by
    let p : Vec d →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact DFunLike.congr_fun (p.hasFDerivAt.comp t hq.differentiableAt.hasFDerivAt).fderiv v
  change AnalyticAt ℂ U (b t) at ha
  change fderiv ℂ (U ∘ b) t v = U (b t) * ∑ i, fderiv ℂ (fun s => q s i) t v • _
  trans fderiv ℂ U (b t) (fderiv ℂ q t v)
  · exact DFunLike.congr_fun (ha.differentiableAt.hasFDerivAt.comp t hd).fderiv v
  conv_lhs => rw [← (Pi.basisFun ℂ (Fin d)).sum_repr (fderiv ℂ q t v)]
  simp only [map_sum, map_smul, Pi.basisFun_repr, hcol, Finset.mul_sum, mul_smul_comm]
  simp only [hstep]

end
end ZilberPink.Coordinates.HorizontalDimension.JetFrame

/-! ## The Wronskian gives a differential system for the period line -/

namespace ZilberPink.Coordinates.HorizontalDimension.JetFrame

open Matrix Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {d r : ℕ} {G : B.M.CoverProjection d}
  {V : Variation G.sourceModel.M r} {W : PeriodSpan G V} (D : JetFrame W)

def flagEquation : FlagEquation D.base (V.pullback D.regular) where
  m := W.m
  n := d
  col := D.col
  I x := (W.I x.val).comp (D.T x.val).mulVecLin
  R x := ((D.T x.val)⁻¹).mulVecLin.comp (W.R x.val)
  left x := reframe_left _ _ (W.left x.val) (D.unit x.property)
  F := D.F
  u := fun i y => projection G y.val i
  A := fun y i => D.coef (Pi.basisFun ℂ (Fin d) i) y.val
  system := D.pfaffian
  transition x := by
    refine ((D.regular.preimage_near (W.overlap x.val)).and (D.relative_frame x)).mono fun y h hy => ?_
    let C := FlagLine.rep V.label (V.transition (show y.val ∈ V.patch x.val from hy) (V.covers _)).l
    change ((W.I y.val).comp (D.T y.val).mulVecLin).range.map C.mulVecLin =
        ((W.I x.val).comp (D.T x.val).mulVecLin).range ∧
      ∃ a : ℂ, a ≠ 0 ∧ D.F x y = a • LinearMap.toMatrix'
        ((((D.T x.val)⁻¹).mulVecLin.comp (W.R x.val)).comp
          (C.mulVecLin.comp ((W.I y.val).comp (D.T y.val).mulVecLin)))
    rw [reframe_range (W.I x.val) (D.unit x.property),
      reframe_range (W.I y.val) (D.unit y.property), reframe_change]
    exact ⟨h.1 hy, h.2 hy⟩
  flag x := by
    let y := x.val
    have h := (FlagLine.localFrame_spec G V y).flags.self_of_nhds
    simp only [Function.comp_apply, localCoord_zero] at h
    obtain ⟨c, hc, he⟩ := FlagLine.proportional V.label h.1 (V.polarized _ _ (V.covers y)).basis h.2
    refine ⟨c, hc, ?_⟩
    change FlagLine.generator V.label (V.H y y) = c • W.I y ((D.T y).mulVec (Pi.single D.col 1))
    rw [he, mulVec_single_one, D.column]
    exact congrArg (fun v => c • v) (W.recover y).self_of_nhds.symm

end
end ZilberPink.Coordinates.HorizontalDimension.JetFrame

/-! ## A line equation on a smooth patch of every algebraic locus -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Topology
noncomputable section

/-- The smooth locus, the open of the covering projection, and the
nonvanishing Wronskian open yield a single patch of the original locus. -/
theorem exists_flagEquation {B : ModelObj} {r : ℕ} (V : Variation B.M r) (Y : Subvariety B.X) :
    ∃ P : Patch B Y, Nonempty (FlagEquation P.piece.B (V.pullback P.piece.regular)) := by
  let P : Patch B Y := ⟨_, B.M.isOpen_goodCoordinates _ _, B.M.exists_goodCoordinates Y, inter_subset_left⟩
  obtain ⟨n,⟨G⟩⟩ := P.piece.B.M.exists_coverProjection
  have hg : G.sourceModel.M.RegularInCharts P.piece.B.M Subtype.val :=
    (P.piece.B.M.sameCoordinates_restrictOpen G.openU).regular
  let V' := V.pullback (P.piece.regular.comp hg)
  obtain ⟨W⟩ := FlagLine.exists_periodSpan G V'
  obtain ⟨E⟩ := W.exists_frame
  let U := E.badᶜ
  have hn : U.Nonempty := E.exists_good
  let D : Set P.piece.B.X := Subtype.val '' U
  have hd : IsOpen D := G.openU.isOpenMap_subtype_val _ E.closed_bad.isOpen_compl
  obtain ⟨T,hT,he⟩ := isOpen_induced_iff.mp hd
  change P.piece.val ⁻¹' T = D at he
  obtain ⟨x,hx⟩ := hn.image (Subtype.val : G.sourceModel.X → P.piece.B.X)
  have hx' : P.piece.val x ∈ T := he.ge hx
  let Q : Patch B Y :=
    ⟨P.U ∩ T, P.isOpen.inter hT, ⟨x.val,⟨x.property.1,hx'⟩,x.property.2⟩,
      fun _ h => P.good ⟨h.1.1,h.2⟩⟩
  let b (y : Q.piece.B.X) : P.piece.B.X := ⟨y.val,y.property.1.1,y.property.2⟩
  have hb (y) : b y ∈ D := he.le y.property.1.2
  let c (y : Q.piece.B.X) : G.sourceModel.X :=
    ⟨b y, by obtain ⟨z,_,hz⟩ := hb y; exact hz ▸ z.property⟩
  have hc (y : Q.piece.B.X) : c y ∈ U := by
    obtain ⟨z,hz,he⟩ := hb y
    rwa [show c y = z from Subtype.ext he.symm]
  let f : Q.piece.B.X → E.base.X := fun y => ⟨c y,hc y⟩
  have hf : Q.piece.B.M.RegularInCharts E.base.M f := Q.piece.regular
  exact ⟨Q,⟨E.flagEquation.pullback hf⟩⟩

end
end ZilberPink.Coordinates.HorizontalDimension
