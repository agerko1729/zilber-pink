import ZilberPink.Recenter.Paths
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import ZilberPink.SpinRotateFixed
import ZilberPink.SpinInnerRay
import ZilberPink.FlagJets.Generic
import ZilberPink.SpinCrossPieces

/-!
# Spanning and rigidity of a moving Hodge line
-/

/-!
## Projective rigidity of a spanning analytic germ

An analytic germ contained in a finite union of eigenspaces lies in
one of them. We use a single left eigenvector and analytic cancellation
to express this observation without any diagonalizability assumption.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Matrix Set Filter
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}

private theorem cancel_germ {u v : E → ℂ} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (hn : ¬ ∀ᶠ t in 𝓝 0, u t = 0) (h : ∀ᶠ t in 𝓝 0, u t ≠ 0 → v t = 0) :
    ∀ᶠ t in 𝓝 0, v t = 0 := by
  letI := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.mp (hu.eventually_analyticAt.and (hv.eventually_analyticAt.and h))
  have hv' : AnalyticOnNhd ℂ v (Metric.ball 0 R) := fun _ ht => (hb ht).2.1
  obtain ⟨x, hx, hn'⟩ : ∃ x ∈ Metric.ball 0 R, u x ≠ 0 := by
    by_contra! he
    exact hn (Filter.mem_of_superset (Metric.ball_mem_nhds _ hR) he)
  have hz : ∀ᶠ t in 𝓝 x, v t = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx, (hb hx).1.continuousAt.eventually_ne hn'] with y hy hn
    exact (hb hy).2.2 hn
  exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hR)
    (hv'.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hx hz)

/-- No linear equation holds on a neighborhood of zero. -/
def SpanningGerm (f : E → Vec r) : Prop :=
  ∀ w : Vec r, (∀ᶠ t in 𝓝 0, w ⬝ᵥ f t = 0) → w = 0

/-- Collinearity written by minors, also defined at zeros of the lifts. -/
def Carries (A : Mat r) (f g : E → Vec r) : Prop :=
  ∀ᶠ t in 𝓝 0, ∀ i j, (A.mulVec (f t)) i * g t j = (A.mulVec (f t)) j * g t i

private theorem dot_analytic {f : E → Vec r} (hf : AnalyticAt ℂ f 0) (w : Vec r) :
    AnalyticAt ℂ (fun x => w ⬝ᵥ f x) 0 :=
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_pi_iff.mp hf i)

private theorem scalar_of_minors {x y : Vec r} (h : ∀ i j, x i * y j = x j * y i)
    {j : Fin r} (hj : y j ≠ 0) : ∃ a : ℂ, x = a • y := by
  refine ⟨x j / y j, funext fun i => ?_⟩
  change x i = x j / y j * y i
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  exact h i j

variable {f g : E → Vec r} {A B : Mat r}

/-- If B is invertible, every solution A of the same collinearity
equations is a scalar multiple of B, including singular solutions. -/
theorem projective_rigidity (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hs : SpanningGerm f) (hn : ¬ ∀ᶠ t in 𝓝 0, g t = 0)
    (hb : B.det ≠ 0) (ha : Carries A f g) (he : Carries B f g) :
    ∃ c : ℂ, A = c • B := by
  obtain ⟨j, hj⟩ : ∃ j, ¬ ∀ᶠ t in 𝓝 0, g t j = 0 := by
    by_contra h
    have h' : ∀ j, ∀ᶠ t in 𝓝 0, g t j = 0 := fun j => not_not.mp (fun hn => h ⟨j, hn⟩)
    exact hn ((eventually_all.mpr h').mono fun t ht => funext ht)
  letI : Nonempty (Fin r) := ⟨j⟩
  let T : Module.End ℂ (Vec r) := (A * B⁻¹).transpose.mulVecLin
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv' : v ᵥ* (A * B⁻¹) = c • v := by
    simpa only [T, mulVecLin_apply, mulVec_transpose] using hv.apply_eq_smul
  have hB := isUnit_iff_ne_zero.mpr hb
  have hA : v ᵥ* A = c • (v ᵥ* B) := by
    rw [← smul_vecMul, ← hv', vecMul_vecMul, mul_assoc, nonsing_inv_mul _ hB, mul_one]
  have hV : ¬ ∀ᶠ t in 𝓝 0, (v ᵥ* B) ⬝ᵥ f t = 0 := by
    intro hz
    have h := congrArg (fun z => z ᵥ* B⁻¹) (hs _ hz)
    apply hv.2
    simpa only [vecMul_vecMul, mul_nonsing_inv _ hB, vecMul_one, zero_vecMul] using h
  let u := fun t => ((v ᵥ* B) ⬝ᵥ f t) * g t j
  have hg' := analyticAt_pi_iff.mp hg j
  have hu : AnalyticAt ℂ u 0 := (dot_analytic hf _).mul hg'
  have hu' : ¬ ∀ᶠ t in 𝓝 0, u t = 0 := fun h =>
    hj (cancel_germ (dot_analytic hf _) hg' hV (h.mono fun _ ht hne => (mul_eq_zero.mp ht).resolve_left hne))
  refine ⟨c, funext fun i => sub_eq_zero.mp (hs (A i - c • B i) ?_)⟩
  apply cancel_germ hu (dot_analytic hf _) hu'
  filter_upwards [ha, he] with t ha he ht
  obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨a, ha⟩ := scalar_of_minors ha hb'
  obtain ⟨b, hb⟩ := scalar_of_minors he hb'
  have h₁ : a * (v ⬝ᵥ g t) = (c*b) * (v ⬝ᵥ g t) := by
    have h := congrArg (fun u => u ⬝ᵥ f t) hA
    simpa only [smul_dotProduct, ← dotProduct_mulVec, ha, hb, dotProduct_smul, smul_eq_mul, mul_assoc] using h
  have h₂ : v ⬝ᵥ g t ≠ 0 := by
    intro h
    exact ha' (by rw [← dotProduct_mulVec, hb, dotProduct_smul, h, smul_zero])
  rw [sub_dotProduct, smul_dotProduct, sub_eq_zero]
  change (A.mulVec (f t)) i = (c • B.mulVec (f t)) i
  rw [ha, hb, mul_right_cancel₀ h₂ h₁, mul_smul]

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Moving null lines, including at points of ramification

The middle coordinate divided by the highest coordinate is a
parameter on the conic. A nonconstant germ in this parameter
spans the ambient three-dimensional space.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Fuchsian.SpinSquare Rotation Matrix Filter
open scoped Topology
noncomputable section

variable {a : Fin 3 → ℤ} {Q : Matrix (Fin 3) (Fin 3) ℚ} {B : Mat 3}
    (J : Indices a) (hB : Polarized 0 a Q B)
    {u v : ℂ → Vec 3}

def parameter (J : Indices a) (B : Mat 3) (u : ℂ → Vec 3) (t : ℂ) : ℂ :=
  component B J.j (u t) / component B J.i (u t)

structure MovingConic (a : Fin 3 → ℤ) (Q : Matrix (Fin 3) (Fin 3) ℚ) (B : Mat 3)
    (u : ℂ → Vec 3) : Prop where
  analytic : AnalyticAt ℂ u 0
  nonzero : u 0 ≠ 0
  high : u 0 ∈ piece a B 1
  null : ∀ᶠ t in 𝓝 0, pairing Q (u t) (u t) = 0
  moves : ¬ ∀ᶠ t in 𝓝 0, ∃ c : ℂ, u 0 = c • u t

namespace MovingConic

variable (h : MovingConic a Q B u)

include hB J h in
theorem parametrized : AnalyticAt ℂ (parameter J B u) 0 ∧ parameter J B u 0 = 0 ∧
    ¬ ∀ᶠ t in 𝓝 0, parameter J B u t = parameter J B u 0 := by
  obtain ⟨hi, hj, _⟩ := J.top hB.basis h.nonzero h.high
  have ht (i) : AnalyticAt ℂ (fun t => component B i (u t)) 0 :=
    ((component B i).analyticAt _).comp h.analytic
  have h₀ : parameter J B u 0 = 0 := by simp [parameter, hj]
  refine ⟨(ht _).div (ht _) hi, h₀, fun hz => h.moves ?_⟩
  filter_upwards [hz, h.null, (ht J.i).continuousAt.eventually_ne hi] with t ha hb hc
  apply same_ray J hB h.null.self_of_nhds hb hi hc
  unfold parameter at ha
  exact (mul_comm _ _).trans ((div_eq_div_iff hc hi).mp ha)

include hB J h in
theorem spans (w : Vec 3) (hw : ∀ᶠ t in 𝓝 0, w ⬝ᵥ u t = 0) : w = 0 := by
  let b := w ᵥ* B
  let f := parameter J B u
  obtain ⟨hf, hz, hm⟩ := h.parametrized J hB
  obtain ⟨c, hc, he⟩ := J.conic_ne hB
  have hb : b ᵥ* B⁻¹ = w := by
    rw [show b = w ᵥ* B from rfl, vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.basis), vecMul_one]
  have hi := (J.top hB.basis h.nonzero h.high).1
  have ht : ∀ᶠ t in 𝓝 0, b J.i + b J.j * f t + b J.k * c * f t ^ 2 = 0 := by
    filter_upwards [hw, h.null, ((component B J.i).continuous.continuousAt.comp h.analytic.continuousAt).eventually_ne hi]
      with t hw' hu hn
    rw [← hb, ← dotProduct_mulVec] at hw'
    have h₁ : a J.k < a J.j := by rw [J.hk, J.hj]; norm_num
    have h₂ : a J.j < a J.i := by rw [J.hj, J.hi]; norm_num
    have hs : ∑ l, b l * component B l (u t) =
        b J.k * component B J.k (u t) + b J.j * component B J.j (u t) + b J.i * component B J.i (u t) := by
      have hk : J.k ≠ J.j := fun h => h₁.ne (congrArg a h)
      have hj : J.j ≠ J.i := fun h => h₂.ne (congrArg a h)
      have hl : J.k ≠ J.i := fun h => (h₁.trans h₂).ne (congrArg a h)
      have hall : Finset.univ = {J.k, J.j, J.i} := by
        ext l
        rcases J.cases l with rfl|rfl|rfl <;> simp
      simp [hall, hk, hj, hl, add_assoc]
    change (∑ l, b l * component B l (u t)) = 0 at hw'
    rw [hs] at hw'
    change component B J.i (u t) ≠ 0 at hn
    unfold f parameter
    field_simp
    linear_combination component B J.i (u t) * hw' - b J.k * he (u t) hu
  change f 0 = 0 at hz
  have hi' : b J.i = 0 := by simpa [hz] using ht.self_of_nhds
  have hn : ∀ᶠ t in 𝓝[≠] 0, f t ≠ 0 :=
    hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun he => hm (he.mono fun _ hh => hh.trans hz.symm))
  have hu : ∀ᶠ t in 𝓝[≠] 0, b J.j + b J.k * c * f t = 0 := by
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds, hn] with t ht' hn'
    apply (mul_eq_zero.mp ?_).resolve_right hn'
    rw [hi'] at ht'
    linear_combination ht'
  have ha : ContinuousAt (fun t => b J.j + b J.k * c * f t) 0 :=
    continuousAt_const.add (continuousAt_const.mul hf.continuousAt)
  have hj : b J.j = 0 := by
    have hh := tendsto_nhds_unique (ha.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hu.mono fun _ hh => hh.symm))
    simpa [hz] using hh
  obtain ⟨t, ht', hn'⟩ := (hu.and hn).exists
  have hk : b J.k = 0 := by simpa [hj, hc, hn'] using ht'
  have hb' : b = 0 := by
    funext l
    rcases J.cases l with rfl|rfl|rfl <;> assumption
  rw [←hb, hb', zero_vecMul]

end MovingConic
end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Highest lines on a punctured line

Positive period dimension excludes a fixed highest line on a disk.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Fuchsian Fuchsian.SpinSquare Rotation Matrix Filter AffineLine PlaneVariation
open scoped Topology
noncomputable section
variable {a b : Fin 3 → ℤ} {Q S : Matrix (Fin 3) (Fin 3) ℚ} {B C : Mat 3}
    {u v : ℂ → Vec 3}

theorem analytic_action {A : Mat 3} (h : AnalyticAt ℂ u 0) :
    AnalyticAt ℂ (fun t => A.mulVec (u t)) 0 :=
  ((LinearMap.toContinuousLinearMap A.mulVecLin).analyticAt _).comp h

theorem MovingConic.transport (h : MovingConic a Q B u) {R : RationalChange 3}
    (he : Cross.Similarity Q S R) (ht : R.l.mulVec (u 0) ∈ piece b C 1) :
    MovingConic b S C (fun t => R.l.mulVec (u t)) := by
  obtain ⟨c, _, hc⟩ := he
  have hl (x : Vec 3) : R.v.mulVec (R.l.mulVec x) = x := by rw [mulVec_mulVec, R.vl, one_mulVec]
  refine ⟨analytic_action h.analytic, ?_, ht, ?_, ?_⟩
  · intro hz
    exact h.nonzero (by rw [←hl (u 0), hz, mulVec_zero])
  · exact h.null.mono fun t hn => by rw [hc, hn, mul_zero]
  intro he
  refine h.moves (he.mono fun t ⟨d, hd⟩ => ⟨d, ?_⟩)
  simpa only [mulVec_smul, hl] using congrArg R.v.mulVec hd

private theorem tendsto_power {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t : ℂ => t^n) (𝓝 0) (𝓝 0) := by
  simpa [hn.ne'] using (continuousAt_pow (0 : ℂ) n).tendsto

theorem SpanningGerm.power (h : SpanningGerm u) (ha : AnalyticAt ℂ u 0) {n : ℕ} (hn : 0 < n) :
    SpanningGerm (fun t => u (t^n)) := by
  intro w hw
  apply h w
  have hf : AnalyticAt ℂ (fun t => w ⬝ᵥ u t) 0 := by
    unfold dotProduct
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_pi_iff.mp ha i)
  refine hf.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun he => ?_
  have hh := (tendsto_power hn).eventually (eventually_nhdsWithin_iff.mp he)
  obtain ⟨t, ⟨hz, hv⟩, ht⟩ := (((hw.and hh).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
  exact hv (pow_ne_zero _ ht) hz

variable {P T : Finset ℂ} {V : Variation (AffineLine.model P) 3} {W : Variation (AffineLine.model T) 3}
    {i : Space P} {j : Space T}

/-- A nonvanishing germ of highest vectors in the flat marking at zero. -/
structure HighestCurve (V : Variation (AffineLine.model P) 3) (i : Space P)
    (u : ℂ → Vec 3) : Prop where
  center : coord i = 0
  analytic : AnalyticAt ℂ u 0
  nonzero : u 0 ≠ 0
  highest : ∀ᶠ t in 𝓝 0, line P t ∈ V.patch i ∧ u t ∈ piece V.label (V.H i (line P t)) 1

theorem HighestCurve.conic (h : HighestCurve V i u) (hw : V.weight = 0) (hp : 0 < V.data.p (whole (Space P))) :
    MovingConic V.label (V.Q i) (V.H i i) u := by
  have hz : line P 0 = i := by rw [←h.center, line_coord]
  have hB := V.polarized i i (V.covers i)
  rw [hw] at hB
  refine ⟨h.analytic, h.nonzero, by simpa only [hz] using h.highest.self_of_nhds.2, ?_, ?_⟩
  · exact h.highest.mono fun t ht => (V.polarized _ _ ht.1).orthogonal 1 1 _ _ ht.2 ht.2 (by omega)
  intro ht
  apply no_fixed_ray (i := i) hw (shape_of_adjacent hB (V.adjacent_of_positive_period hp)) hp h.nonzero
  have hk : ∀ᶠ t in 𝓝 (coord i), u 0 ∈ piece V.label (V.H i (line P t)) 1 := by
    rw [h.center]
    filter_upwards [ht, h.highest] with t he hh
    obtain ⟨d, hd⟩ := he
    rw [hd]
    exact FiniteMonodromy.columns_smul hh.2 d
  refine ⟨0, by simp, {v | u 0 ∈ piece V.label (V.H i (line P (v 1))) 1}, ?_, fun _ _ ht => by simpa using ht⟩
  rw [chart_zero]
  have ha : Continuous (fun v : Vec 2 => v 1) := continuous_apply _
  exact (ha.continuousAt (x := ![1, coord i])).eventually hk

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Positive period dimension on the encoding arc
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Fuchsian Fuchsian.SpinSquare Rotation Matrix Filter PlaneVariation
open scoped Topology
noncomputable section

variable {d N r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {x : (obj p hp).X}

theorem exists_moving_arc (x : (obj p hp).X) (h : 0 < V.data.p (whole (obj p hp).X)) :
    ∃ N : ℕ, 0 < (V.pullback (regular_arcMap x N)).data.p (whole (AffineLine.Space (punctures x N))) := by
  obtain ⟨N, _, hN⟩ := uniform_arc r p.totalDegree
  let o := AffineLine.of 0 (zero_notMem_punctures x N)
  let W := V.pullback (regular_arcMap x N)
  have he := (hN d p hp le_rfl x r le_rfl V).2.2
  have hpos : 0 ≤ W.data.p (whole (AffineLine.Space (punctures x N))) := Int.natCast_nonneg _
  refine ⟨N, lt_of_le_of_ne' hpos fun hz => ?_⟩
  apply V.lie_monodromy_ne_bot_of_period_pos (B := obj p hp) x h
  rw [←he]
  apply Submodule.finrank_eq_zero.mp
  exact W.monodromyDimension_zero_of_period_zero (A := LineProduct.base (punctures x N)) o hz

end
end ZilberPink.Coordinates.FlagJets.Recenter
