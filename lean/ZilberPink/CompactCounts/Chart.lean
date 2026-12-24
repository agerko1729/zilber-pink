import ZilberPink.CompactCounts.Markings
import ZilberPink.ComplexGerms
import ZilberPink.PeriodBounds.Counting

/-! # The analytic rank hypothesis for a count of projections -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Filter
open scoped Topology
variable {n s j : ℕ}

/-- If an immersed incident germ through a sample point moves in the projection v,
its dimension is strictly less than the algebraic dimension allowed for w. -/
structure RankCondition (S W : Set (Vec n)) (v : Vec n → Vec j) (w : Vec n → Vec s) : Prop where
  sub : S ⊆ W
  equations : ComplexGerms.ZerosAt W 0
  projection : AnalyticAt ℂ v 0
  witness : AnalyticAt ℂ w 0
  constant : ∀ {d q : ℕ} {g : Vec d → Vec n}, AnalyticAt ℂ g 0 → g 0 ∈ S →
    (∀ᶠ t in 𝓝 0, g t ∈ W) → Function.Injective (fderiv ℂ g 0) →
    DimAtMost (𝓝 0) (w ∘ g) q → q ≤ d →
    ∀ᶠ t in 𝓝 0, v (g t) = v (g 0)

end ZilberPink.Coordinates.HorizontalDimension

/-!
## Local coordinates for the incidence of marked projectors

Use all affine chart coordinates and all operator entries, translated
to put the limiting pair at the origin. A smooth local plot supplies
a base point for every parameter. Impose the equations requiring its
chart to match the parameter. Thus along the incidence relation the
pair recovers every parameter, including along immersed germs.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter EndHodge GradeProjection GradingProjector ComplexGerms
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r n : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}
  {i x : B.X} {P₀ : Mat (r*r)} {G : Ultrafilter (B.M.Points × Mat (r*r))}

namespace MarkedChart

/-- A holomorphic frame represents the marked filtration along
the plot. The splitting matrices need not be holomorphic. -/
private theorem preserves_zeros {f : Vec n → B.X} (hf : B.M.Plot f) (hi : f 0 ∈ V.patch i)
    {w : Vec n → Vec ((r*r)*(r*r))} (hw : AnalyticAt ℂ w 0) :
    ZerosAt {t | Preserves (unpack (w t)) V.label (V.H i (f t))} 0 := by
  obtain ⟨H,hH⟩ := V.transversality i n f hf (hf.eventually_of_near (V.openPatch _ _ hi))
  have ha : AnalyticAt ℂ H 0 := analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mpr (hH.analytic j)
  let C := JointGraph.parameters r
  let M := SolutionGraph.space C r
  let g : Vec n → C.X := PeriodAffine.into ∘ w
  have hg : C.M.Plot g := by
    refine ⟨(0 : Fin ((r*r)*(r*r)+1)), .of_forall fun t => AffinePrincipal.nonzero _ _, ?_⟩
    have h : AnalyticAt ℂ (fun t => (Fin.cons 1 (w t) : Vec ((r*r)*(r*r)+1))) 0 := by
      refine analyticAt_pi_iff.mpr fun j => Fin.cases ?_ (fun k => ?_) j
      · simpa only [Fin.cons_zero] using (analyticAt_const : AnalyticAt ℂ (fun _ : Vec n => (1:ℂ)) 0)
      simpa only [Fin.cons_succ] using analyticAt_pi_iff.mp hw k
    exact h.congr (.of_forall fun t => (PeriodAffine.chart_into (w t)).symm)
  obtain ⟨k,hk,he,hm⟩ := SolutionGraph.graph_of_plot (B := C) hg ha hH.flags.self_of_nhds.1
  let P : M.X → Mat (r*r) := fun y => unpack (AffinePrincipal.vec _ (SolutionGraph.project y))
  have hP : RegularMatrix M P := fun j l =>
    (AffinePrincipal.sliceCoord_regular _ one_ne_zero (Segre.index j l)).comp (SolutionGraph.regular C r)
  have h := preserves_closed V.label hP (SolutionGraph.regular_matrix C r) SolutionGraph.unit
  have hz : ZerosAt {t | Preserves (P (k t)) V.label (SolutionGraph.matrix (k t))} 0 :=
    (M.M.chartAnalyticSet_of_isClosed h).plot_analytic hk
  apply hz.congr
  filter_upwards [hm, hH.flags] with t ht hflag
  have hM : P (k t) = unpack (w t) := by
    change unpack (AffinePrincipal.vec _ ((SolutionGraph.project ∘ k) t)) = _
    rw [he]
    exact congrArg unpack (PeriodAffine.coords_into (w t))
  simp only [hM, ht, Preserves, parabolicSpace_eq_of_step_eq hflag.2, Function.comp_apply]

private def locus (V : Variation B.M r) (Y : Subvariety B.X) (i : B.X) (j : Fin B.n)
    (A : Vec n → B.X) (v : Vec n → Vec B.n) (w : Vec n → Vec ((r*r)*(r*r))) : Set (Vec n) :=
  {t | B.M.rep (A t) j ≠ 0 ∧ B.M.chart j (A t) = v t ∧ A t ∈ (Y : Set B.X) ∧
    Preserves (unpack (w t)) V.label (V.H i (A t))}

private theorem zeros {j : Fin B.n} {A : Vec n → B.X} {v : Vec n → Vec B.n}
    {w : Vec n → Vec ((r*r)*(r*r))} (hA : B.M.Plot A) (hi : A 0 ∈ V.patch i)
    (hj : B.M.rep (A 0) j ≠ 0) (hv : AnalyticAt ℂ v 0) (hw : AnalyticAt ℂ w 0) :
    ZerosAt (locus V Y i j A v w) 0 := by
  have hu := hA.eventually_of_near (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)
  have hc := ZerosAt.finiteDimensional ((hA.analytic_chart hj).sub hv)
  have hy : ZerosAt (A ⁻¹' (Y : Set B.X)) 0 := (B.M.chartAnalyticSet_of_isClosed Y.isClosed).plot_analytic hA
  refine (hc.inter (hy.inter (preserves_zeros hA hi hw))).congr ?_
  filter_upwards [hu] with t ht
  change B.M.rep (A t) j ≠ 0 at ht
  simp only [locus, mem_setOf_eq, mem_inter_iff, mem_preimage, Pi.sub_apply, sub_eq_zero,
    Function.comp_apply, ht, ne_eq, not_false_eq_true, true_and]

private def sample (V : Variation B.M r) (Y : Subvariety B.X) (i : B.X) (j : Fin B.n)
    (A : Vec n → B.X) (v : Vec n → Vec B.n) (w : Vec n → Vec ((r*r)*(r*r))) : Set (Vec n) :=
  {t | t ∈ locus V Y i j A v w ∧ point (A t) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
    ∃ (hy : A t ∈ V.patch i) (P : Projector (form (V.Q i)) (subspace (V.chartLieSpace hy))),
      unpack (w t) = P.val}

private theorem rank {j : Fin B.n} {A : Vec n → B.X} {v : Vec n → Vec B.n}
    {w : Vec n → Vec ((r*r)*(r*r))} {C : Vec B.n × Mat (r*r) → Vec n}
    (hA : B.M.Plot A) (hi : A 0 ∈ V.patch i) (hj : B.M.rep (A 0) j ≠ 0)
    (hv : ∀ t, AnalyticAt ℂ v t) (hw : ∀ t, AnalyticAt ℂ w t)
    (hC : ∀ z, AnalyticAt ℂ C z) (hrec : ∀ t, C (v t, unpack (w t)) = t) :
    RankCondition (sample V Y i j A v w) (locus V Y i j A v w) v w := by
  refine ⟨fun _ ht => ht.1, zeros hA hi hj (hv 0) (hw 0), hv 0, hw 0, ?_⟩
  intro d q g hg ht hW hI hdep hle
  obtain ⟨_,ho,hi,S,he⟩ := ht
  let f := A ∘ g
  let P := fun t => unpack (w (g t))
  have hj : ∀ᶠ t in 𝓝 0, B.M.rep (f t) j ≠ 0 := hW.mono fun _ h => h.1
  have hv' : B.M.chart j ∘ f =ᶠ[𝓝 0] v ∘ g := hW.mono fun _ h => h.2.1
  have hf : B.M.Plot f := ⟨j,hj,((hv _).comp hg).congr hv'.symm⟩
  have hP : AnalyticAt ℂ P 0 :=
    ((unpackEquiv (r*r)).toLinearMap.toContinuousLinearMap.analyticAt _).comp ((hw _).comp hg)
  let b := fun t => (B.M.chart j (f t), P t)
  have hb : AnalyticAt ℂ b 0 := (hf.analytic_chart hj.self_of_nhds).prod hP
  have hb' : g =ᶠ[𝓝 0] C ∘ b := by
    filter_upwards [hv'] with t ht
    change B.M.chart j (f t) = v (g t) at ht
    change g t = C (B.M.chart j (f t), P t)
    rw [ht]
    exact (hrec (g t)).symm
  have hd : Function.Injective (fderiv ℂ b 0) := by
    have h := ((hC _).differentiableAt.hasFDerivAt.comp 0 hb.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hb'
    intro u v he
    exact hI ((DFunLike.congr_fun h.fderiv u).trans
      ((congrArg (fderiv ℂ C (b 0)) he).trans (DFunLike.congr_fun h.fderiv v).symm))
  have hp : DimAtMost (𝓝 0) (pack ∘ P) q := by
    rwa [show pack ∘ P = w ∘ g from funext fun t => pack_unpack _]
  have heq : ∀ᶠ t in 𝓝 0, f t = f 0 := by
    by_contra hm
    exact hle.not_gt (JointGraph.marked_incidence_germ hf hi hP (hW.mono fun _ h => h.2.2.1)
      ho S he (hW.mono fun _ h => h.2.2.2) hp hm hj.self_of_nhds hd)
  filter_upwards [heq,hv'] with t ht h
  exact h.symm.trans ((congrArg (B.M.chart j) ht).trans hv'.self_of_nhds)

end MarkedChart

open HodgeSum

/-- Lift an ultrafilter of marked optimal pairs into the translated
chart. Equal projection coordinates determine the same base point.
The limit itself need not be optimal or carry the limiting projector. -/
theorem marked_chart (hx : x ∈ V.patch i) (hG : (G : Filter _) ≤ 𝓝 (B.M.point x, P₀))
    (ho : ∀ᶠ z in (G : Filter (B.M.Points × Mat (r*r))),
      point (pairValue z) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
        ∃ (hy : pairValue z ∈ V.patch i) (P : Projector (form (V.Q i)) (subspace (V.chartLieSpace hy))),
          z.2 = P.val) :
    ∃ (n j : ℕ) (T W : Set (Vec n)) (v : Vec n → Vec j) (w : Vec n → Vec ((r*r)*(r*r)))
      (A : Vec n → B.X), RankCondition T W v w ∧
      (∀ t ∈ T, ∀ t' ∈ T, v t = v t' → A t = A t') ∧
      ∀ U ∈ 𝓝 (0 : Vec n), ∀ᶠ z in (G : Filter (B.M.Points × Mat (r*r))),
        ∃ t ∈ T ∩ U, A t = pairValue z ∧ w t = pack z.2 := by
  obtain ⟨Q⟩ := B.smooth.2.exists_local_plot x
  have hj := (Q.recovers.self (mem_univ x)).1
  let m := (r*r)*(r*r)
  let a := B.M.chart Q.j x
  let b := pack P₀
  let v := fun t : Vec (B.n+m) => left t + a
  let w := fun t : Vec (B.n+m) => right t + b
  let A := Q.g ∘ Q.q ∘ v
  let C := fun z : Vec B.n × Mat (r*r) => Fin.append (z.1 - a) (pack z.2 - b)
  have hv (t) : AnalyticAt ℂ v t := (Segre.analyticAt_restrict _ _).add analyticAt_const
  have hw (t) : AnalyticAt ℂ w t := (Segre.analyticAt_restrict _ _).add analyticAt_const
  have hv₀ : v 0 = a := zero_add a
  have hq : (Q.q ∘ v) 0 = 0 := (congrArg Q.q hv₀).trans Q.origin
  have h₀ : A 0 = x := (congrArg Q.g hq).trans Q.center
  have hA : B.M.Plot A := by
    have h : B.M.Plot (fun t => Q.g ((Q.q ∘ v) 0 + t)) := by simpa only [hq,zero_add] using Q.plot
    exact h.comp_at (Q.analytic.comp_of_eq (hv 0) hv₀)
  have hC (z) : AnalyticAt ℂ C z := by
    have h₁ : AnalyticAt ℂ (fun z : Vec B.n × Mat (r*r) => z.1 - a) z :=
      analyticAt_fst.sub analyticAt_const
    have h₂ : AnalyticAt ℂ (fun z : Vec B.n × Mat (r*r) => pack z.2 - b) z :=
      (((unpackEquiv (r*r)).symm.toLinearMap.toContinuousLinearMap.analyticAt _).comp
        analyticAt_snd).sub analyticAt_const
    refine analyticAt_pi_iff.mpr fun k => Fin.addCases (fun l => ?_) (fun l => ?_) k
    · simpa only [C, Fin.append_left] using analyticAt_pi_iff.mp h₁ l
    simpa only [C, Fin.append_right] using analyticAt_pi_iff.mp h₂ l
  have hrec (t) : C (v t, unpack (w t)) = t := by
    apply ext_vec <;> simp [C, v, w, pack_unpack]
  have hc₀ : C (a,P₀) = 0 := by
    have he : w 0 = b := zero_add b
    simpa only [hv₀,he,b,unpack_pack] using hrec 0
  let T := MarkedChart.sample V Y i Q.j A v w
  let W := MarkedChart.locus V Y i Q.j A v w
  refine ⟨B.n+m, B.n, T, W, v, w, A,
    MarkedChart.rank hA (h₀.symm ▸ hx) (h₀.symm ▸ hj) hv hw hC hrec,
    fun _ _ _ _ he => congrArg (Q.g ∘ Q.q) he, fun U hU => ?_⟩
  let D := fun z : B.M.Points × Mat (r*r) => (B.M.chart Q.j (pairValue z), z.2)
  have hf := (continuous_fst.tendsto _).mono_left hG
  have hd : Tendsto D G (𝓝 (a,P₀)) :=
    ((B.M.continuousAt_chart hj).tendsto.comp hf).prodMk_nhds ((continuous_snd.tendsto _).mono_left hG)
  have ht : Tendsto (C ∘ D) G (𝓝 0) := hc₀ ▸ (hC _).continuousAt.tendsto.comp hd
  have hr := Q.recovers.mono (fun y h => h (mem_univ y))
  have hr' := hf.eventually ((B.M.eventually_point_iff x (fun y =>
    B.M.rep (B.M.value y) Q.j ≠ 0 ∧ Q.g (Q.q (B.M.chart Q.j (B.M.value y))) = B.M.value y)).mpr hr)
  filter_upwards [ho, ht.eventually hU, hr'] with z ho ht hr
  let t := C (D z)
  have h₁ : v t = B.M.chart Q.j (pairValue z) := by simp [v,t,C,D]
  have h₂ : w t = pack z.2 := by simp [w,t,C,D]
  have h₃ : A t = pairValue z := (congrArg (Q.g ∘ Q.q) h₁).trans hr.2
  refine ⟨t,⟨?_,ht⟩,h₃,h₂⟩
  obtain ⟨ho,hy,P,hp⟩ := ho
  simp only [T, MarkedChart.sample, MarkedChart.locus, mem_setOf_eq]
  rw [h₃, h₂, unpack_pack]
  refine ⟨⟨hr.1,h₁.symm,ho.1 rfl,?_⟩,ho,hy,P,hp⟩
  rw [hp]
  exact (full_incidence hy P).2.2.2

end
end ZilberPink.Coordinates.HorizontalDimension
