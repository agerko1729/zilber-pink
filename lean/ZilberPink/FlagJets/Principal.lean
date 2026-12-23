import ZilberPink.FlagJets.Curve
import ZilberPink.BKUPathSecant
import ZilberPink.FlagJets.Encode

/-!
# Lines and polynomial arcs through points of a principal open

## Restricting a local period flag to affine lines

On a principal affine open every line through an ordinary point
misses the base in at most the degree of its defining polynomial
many parameters. The lowering coordinates are taken in one fixed
central frame on all these lines.
-/

namespace ZilberPink.Coordinates.FlagJets
open AffinePrincipal Matrix Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {r d : ℕ} {p : PrimeChart.Pol d} (x : part p)

/-- Translation in the affine chart, with a dummy value on the deleted set. -/
def shift (u : Vec d) : part p :=
  if h : MvPolynomial.eval ((back p x).val + u) p ≠ 0 then into p ⟨_, h⟩ else x

@[simp] theorem shift_zero : shift x 0 = x := by
  have h : MvPolynomial.eval (back p x).val p ≠ 0 := (back p x).property
  simp only [shift, add_zero, dif_pos h]
  exact into_back p x

private theorem chart_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Vec d} {t : E} (ha : AnalyticAt ℂ f t) (hn : MvPolynomial.eval ((back p x).val + f t) p ≠ 0) :
    AnalyticAt ℂ (fun z => (model p).chart 0 (shift x (f z))) t := by
  let g := fun z => (back p x).val + f z
  have hg : AnalyticAt ℂ g t := analyticAt_const.add ha
  have hc : ContinuousAt (fun z => MvPolynomial.eval (g z) p) t :=
    p.continuous_eval.continuousAt.comp hg.continuousAt
  have hh : AnalyticAt ℂ (fun z => (Fin.cons 1 (g z) : Vec (d+1))) t :=
    analyticAt_pi_iff.mpr fun i => Fin.cases analyticAt_const (fun j => analyticAt_pi_iff.mp hg j) i
  refine hh.congr ?_
  filter_upwards [hc.eventually_ne hn] with s hs
  rw [shift, dif_pos hs, chart_into]

theorem plot_shift : (model p).Plot (shift x) :=
  ⟨0, .of_forall (fun _ => nonzero p _), chart_shift x analyticAt_id (by rw [add_zero]; exact (back p x).property)⟩

theorem near_iff_shift (P : part p → Prop) :
    (model p).Near x P ↔ ∀ᶠ t in 𝓝 0, P (shift x t) := by
  constructor
  · intro h
    exact (plot_shift x).eventually_of_near (by rwa [shift_zero])
  intro h
  let g := fun v : Vec (d+1) => Fin.tail v - (back p x).val
  have hg : Continuous g := (continuous_pi fun i : Fin d => continuous_apply i.succ).sub continuous_const
  have he : g ((model p).chart 0 x) = 0 := sub_self _
  refine ⟨0, nonzero p x, _, (he ▸ hg.continuousAt.tendsto).eventually h, fun y _ hy => ?_⟩
  have hi : MvPolynomial.eval (back p y).val p ≠ 0 := (back p y).property
  change P (shift x ((back p y).val - (back p x).val)) at hy
  rw [shift, add_sub_cancel, dif_pos hi] at hy
  exact into_back p y ▸ hy

open PunctureChain

theorem shift_curve (v : Vec d) :
    ∃ P : Finset ℂ, 0 ∉ P ∧ P.card ≤ p.totalDegree ∧
      PlaneVariation.Curve (model p) P (fun t => shift x (t • v)) := by
  let w := (back p x).val
  let q := cut w (w+v) p
  have he (t : ℂ) : q.eval t = MvPolynomial.eval (w + t • v) p := by
    simp only [q, eval_cut, secant, add_sub_cancel_left]
  have hz : q.eval 0 ≠ 0 := by rw [he, zero_smul, add_zero]; exact (back p x).property
  have hn : q ≠ 0 := fun h => hz (by rw [h, Polynomial.eval_zero])
  have hh (t : ℂ) : t ∈ q.roots.toFinset ↔ q.eval t = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot]
  refine ⟨q.roots.toFinset, mt (hh 0).mp hz,
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (cut_degree p w (w+v))), ?_⟩
  intro t ht
  exact ⟨0, .of_forall (fun _ => nonzero p _),
    chart_shift x (analyticAt_id.smul analyticAt_const) (fun h => ht ((hh t).mpr ((he t).trans h)))⟩

/-- A lowering frame in the flat marking at the center. -/
structure Normalized (V : Variation (model p) r) (x : part p) (C : Mat r) (F : Vec d → Mat r) : Prop where
  basis : C.det ≠ 0
  analytic : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0
  zero : F 0 = 1
  flags : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 ∧ (∀ i j, V.label j ≤ V.label i → F t i j = (1 : Mat r) i j) ∧
    ∀ q, step V.label (C * F t) q = step V.label (V.H x (shift x t)) q

variable {C : Mat r} {F : Vec d → Mat r}

set_option maxHeartbeats 600000 in
theorem exists_normalized (V : Variation (model p) r) (x : part p) (hc : C.det ≠ 0)
    (he : ∀ q, step V.label C q = step V.label (V.H x x) q) :
    ∃ F, Normalized V x C F := by
  obtain ⟨A, hA⟩ := V.transversality x d (shift x) (plot_shift x)
    ((near_iff_shift x _).mp (V.openPatch _ _ (V.covers _)))
  have h₀ := hA.flags.self_of_nhds
  rw [Function.comp_apply, shift_zero] at h₀
  let B := fun t => A t * ((A 0)⁻¹ * C)
  have heq : B 0 = C := mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h₀.1)
  have hb : AnalyticAt ℂ B 0 := analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr (analytic_mul_frame (B := fun _ => (A 0)⁻¹ * C) hA.analytic (fun _ _ => analyticAt_const) i)
  let F := LowerGauge.sliceCoordinates V.label C ∘ B
  have ht : Tendsto B (𝓝 0) (𝓝 C) := heq ▸ hb.continuousAt.tendsto
  have ha : AnalyticAt ℂ F 0 := (LowerGauge.analytic_sliceCoordinates _ hc).comp_of_eq hb heq
  refine ⟨F, hc, fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i),
    by simp only [F, Function.comp_apply, heq, LowerGauge.sliceCoordinates_self _ hc], ?_⟩
  filter_upwards [hA.flags, ht.eventually (LowerGauge.eventually_sliceCoordinates V.label hc)] with t h h'
  refine ⟨h'.1, h'.2.1, fun q => (h'.2.2 q).trans ?_⟩
  have hs (L R : Mat r) : step V.label (L * R) q = L.mulVec '' step V.label R q := columnSpace_mul ..
  change step V.label (A t * ((A 0)⁻¹ * C)) q = _
  rw [hs, hs, he, ←h₀.2, ←hs, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h₀.1), ←hs, mul_one, h.2, Function.comp_apply]

variable {x} {V : Variation (model p) r}

theorem Normalized.line (h : Normalized V x C F) (v : Vec d) :
    InChart V.label p.totalDegree (fun t => F (t • v)) := by
  obtain ⟨P, hz, hp, hf⟩ := shift_curve x v
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℂ => t • v) from continuous_id.smul continuous_const).tendsto 0
  exact inChart_of_curve V hf hz hp (x := x) (by simpa using V.covers x) h.basis (by simp [h.zero])
    (ht.eventually h.flags)

end
end ZilberPink.Coordinates.FlagJets

/-!
## The translated polynomial arc as a regular map

Delete the roots of the puncturing polynomial on the arc. The
constant term is nonzero, so the resulting line contains zero.
-/

namespace ZilberPink.Coordinates.FlagJets
open AffinePrincipal Set
noncomputable section

variable {d : ℕ} {p : PrimeChart.Pol d} (x : part p) (N : ℕ)

private def restrictArc : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C ((back p x).val i) + Polynomial.X ^ exponent d N i) p

private theorem eval_restrictArc (t : ℂ) :
    (restrictArc x N).eval t = MvPolynomial.eval ((back p x).val + arc d N t) p := by
  let h : PrimeChart.Pol d →+* Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C ((back p x).val i) + Polynomial.X ^ exponent d N i)
  have he : (Polynomial.evalRingHom t).comp h = MvPolynomial.eval ((back p x).val + arc d N t) := by
    ext <;> simp [h, arc]
  exact DFunLike.congr_fun he p

def punctures : Finset ℂ := (restrictArc x N).roots.toFinset

theorem mem_punctures (t : ℂ) :
    t ∈ punctures x N ↔ MvPolynomial.eval ((back p x).val + arc d N t) p = 0 := by
  have hn : restrictArc x N ≠ 0 := by
    intro h
    have he := eval_restrictArc x N 0
    rw [h, Polynomial.eval_zero, arc_zero, add_zero] at he
    exact (back p x).property he.symm
  rw [punctures, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot, eval_restrictArc]

@[simp] theorem zero_notMem_punctures : 0 ∉ punctures x N := by
  rw [mem_punctures, arc_zero, add_zero]
  exact (back p x).property

def arcMap (t : AffineLine.Space (punctures x N)) : part p :=
  shift x (arc d N (AffineLine.coord t))

@[simp] theorem arcMap_zero (h : 0 ∉ punctures x N) : arcMap x N (AffineLine.of 0 h) = x := by
  simp [arcMap]

theorem chart_arcMap (t : AffineLine.Space (punctures x N)) :
    (model p).chart 0 (arcMap x N t) = Fin.cons 1 ((back p x).val + arc d N (AffineLine.coord t)) := by
  have h := mt (mem_punctures x N _).mpr (AffineLine.coord_notMem t)
  rw [arcMap, shift, dif_pos h, chart_into]

theorem regular_arcMap : (AffineLine.model (punctures x N)).RegularInCharts (model p) (arcMap x N) := by
  let q (i : Fin d) : PrimeChart.Pol 2 := MvPolynomial.C ((back p x).val i) + MvPolynomial.X 1 ^ exponent d N i
  refine fun t => ⟨univ, 0, 0, Fin.cons 1 q, fun _ => 1, isOpen_univ, mem_univ _, fun u _ =>
    ⟨by simp, nonzero _ _, fun i => ?_⟩⟩
  simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, div_one, true_and]
  rw [chart_arcMap, AffineLine.chart_zero]
  cases i using Fin.cases
  · simp
  simp [q, arc]

variable (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i))
include hx

private theorem translated_map (σ : ArithmeticAut) (t : ℂ) :
    (back p x).val + arc d N (σ t) = σ ∘ ((back p x).val + arc d N t) := by
  funext i
  simp only [Function.comp_apply, Pi.add_apply, arc, map_add, map_pow, σ.fix (hx i)]

theorem algebraic_punctures (ha : PrimeChart.ArithmeticProjection.Algebraic p) :
    ∀ t ∈ punctures x N, IsAlgebraic ℚ t := by
  intro t ht
  apply algebraic_of_finite_orbit
  apply (punctures x N).finite_toSet.subset
  rintro _ ⟨σ, rfl⟩
  apply (mem_punctures x N _).mpr
  rw [translated_map x N hx, eval_arithmetic σ _ ha, (mem_punctures x N t).mp ht, map_zero]

theorem arcMap_act (hs : (AffineLine.model (punctures x N)).StableOverAlgebraics)
    (ht : (model p).StableOverAlgebraics) (σ : ArithmeticAut) (t : AffineLine.Space (punctures x N)) :
    arcMap x N (hs.act σ t) = ht.act σ (arcMap x N t) := by
  have he : AffineLine.coord (hs.act σ t) = σ (AffineLine.coord t) := by
    have hh := (hs.chart_act σ (x := t) (j := 0) (by simp)).2
    rw [AffineLine.chart_zero, AffineLine.chart_zero] at hh
    exact congrFun hh 1
  apply (model p).eq_of_chart_eq (nonzero p _) (nonzero p _)
  rw [(ht.chart_act σ (nonzero p _)).2, chart_arcMap, chart_arcMap, he, translated_map x N hx]
  funext i
  cases i using Fin.cases <;> simp

end
end ZilberPink.Coordinates.FlagJets
