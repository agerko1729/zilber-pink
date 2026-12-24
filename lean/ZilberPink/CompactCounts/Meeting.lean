import ZilberPink.CompactCounts.Markings
import ZilberPink.CompactCounts.Dependence
import ZilberPink.Isolation.Sections
import ZilberPink.CompactCounts.Samples
import ZilberPink.CompactCounts.Chart
import ZilberPink.CompactCounts.Sheets
import ZilberPink.ResolutionShift
import ZilberPink.CompactCounts.Projection

/-!
# Subpower counts for members meeting a compact set

The incidence and dimension bounds give a common local projection.
Members may extend beyond the compact set. The estimate is in the
least positive integer clearing the rational projector onto the full
generic Mumford–Tate Lie algebra in the integral endomorphism lattice.
-/

/-!
## Incidence through higher-dimensional optima

At a general point of a source-optimal member the local dimension
inequality is sharp only for germs projecting densely to that member.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.JointGraph
open GradeProjection EndHodge Set Filter Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {B : ModelObj} {r d q : ℕ} {V : Variation B.M r}
  {g : Vec d → (base B r).X} {W Y : Subvariety B.X}

theorem incidence_cost (hg : (base B r).M.Plot g) (hi : Immersive (B := base B r) g)
    (hw : Locus (B := B) (fun t => (g t).fst) W)
    (he : operator (g 0) = (V.gradingProjector (g 0).fst).val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (operator (g t)) V.label (V.H (g 0).fst (g t).fst))
    (hdep : DimAtMost (𝓝 0) (fun t => pack (operator (g t))) q) :
    (d : ℤ) + V.data.e W ≤ (q : ℤ) + V.pointOrbitRank (g 0).fst := by
  let U := V.pullback (B.M.regular_fst (parameters r).M)
  obtain ⟨k, hk, hI, hkg, hf, _, hn⟩ := SolutionGraph.exists_flag_lift (B := base B r) U hg hi
  subst g
  obtain ⟨Z,hz⟩ := exists_locus (B := space B r) hk
  let x := project (k 0)
  let L := (regular B r).imageClosure Z
  have hl : Locus (project ∘ k) L := hz.image (regular B r)
  have hW : L = W := hl.unique hw
  have hs := hz.minimal _ (SolutionGraph.normalized_closed (base B r) _ _) hn
  obtain ⟨h₁,h₂,h₃,_⟩ := full_incidence (V.covers x) (V.gradingProjector x)
  obtain ⟨Q⟩ := B.exists_smoothPiece L
  obtain ⟨y, _⟩ := (whole Q.B.X).isIrreducible.1
  change projector (k 0) = (V.gradingProjector x).val at he
  have h := incidence_dimension hk hz hf hs hdep hp (by rw [he]; exact ⟨h₁,h₂,h₃⟩) Q y
  dsimp only at h
  rw [he,fixedSpace_eq (V.gradingProjector x),sup_idem] at h
  change sdim Z + V.data.e L ≤ (q : ℤ) + (V.pullback Q.regular).monodromyOrbitRank y + V.pointOrbitRank x at h
  have hh := lift_bound (V := V) (regular B r) (regular_matrix B r) SolutionGraph.unit hk hI hf hz hl Q y
  change (d : ℤ) + V.data.e W ≤ (q : ℤ) + V.pointOrbitRank x
  rw [←hW]
  omega

open Matrix GradingProjector
open private joint projector_transport preserves_transport dependence_transport joint_immersive operator_joint
  from ZilberPink.CompactCounts.Markings

variable {i : B.X} {j : Fin B.n} {f : Vec d → B.X} {P : Vec d → Mat (r*r)}

theorem marked_cost (hg : B.M.Plot f) (hi : f 0 ∈ V.patch i) (hP : AnalyticAt ℂ P 0)
    (hw : Locus (B := B) f W)
    (S : Projector (form (V.Q i)) (subspace (V.chartLieSpace hi))) (he : P 0 = S.val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (P t) V.label (V.H i (f t)))
    (hdep : DimAtMost (𝓝 0) (pack ∘ P) q) (hj : B.M.rep (f 0) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (f t), P t)) 0)) :
    (d : ℤ) + V.data.e W ≤ (q : ℤ) + V.pointOrbitRank (f 0) := by
  let J := (V.transition (V.covers (f 0)) hi).endChange
  let k := joint (B := B) f (J.act ∘ P)
  obtain ⟨hk,hI⟩ := joint_immersive hg hP J hj hd
  have hM (t) : operator (k t) = J.act (P t) := operator_joint (B := B) f (J.act ∘ P) t
  apply incidence_cost (V := V) (g := k) hk hI hw
  · rw [hM,he]
    exact projector_transport hi S
  · filter_upwards [hp, hg.eventually_of_near (preserves_transport hi)] with t ht h
    rw [hM]
    exact h _ ht
  simp_rw [hM]
  exact dependence_transport hdep J

open RankSections

theorem optimal_equal_of_cost {W' : Subvariety B.X} {x : B.X} (hw : W ∈ optima V.data.e (inside (Y : Set B.X)))
    (hx : x ∈ (W : Set B.X)) (hm : ∀ Z ∈ relative V Y, x ∈ (Z : Set B.X) → W ≤ Z)
    (hw' : W' ≤ Y) (hx' : x ∈ (W' : Set B.X)) (h : sdim W + V.data.e W' ≤ V.pointOrbitRank x) :
    W' = W := by
  obtain ⟨Z,hZ,hW',ha⟩ := exists_relative V hw'
  have hwz := hm Z hZ (hW' hx')
  have hp := V.domain_mono (show point x ≤ W from singleton_subset_iff.mpr hx)
  rw [V.domain_point] at hp
  have hi := sdim_strictMono B.smooth.1
  have hd := hi.monotone hW'
  rw [V.source_defect_sdim] at h
  have he : W = Z := by
    by_contra hn
    have hh := hw.2 Z hZ.1 (lt_of_le_of_ne hwz hn)
    rw [V.source_defect_sdim,V.source_defect_sdim] at hh
    omega
  rw [he] at h hp ⊢
  by_contra hn
  have hd' := hi (lt_of_le_of_ne hW' hn)
  omega

end
end ZilberPink.Coordinates.HorizontalDimension.JointGraph

/-!
## A family with one fixed projector on each fiber

Near a marked base point translate chart coordinates and matrix
entries to the origin. The closed analytic equations impose
parabolic preservation and membership in the fixed input.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.HitChart
open Set Filter HodgeSum EndHodge GradeProjection GradingProjector ComplexGerms
open private MarkedChart.zeros MarkedChart.locus from ZilberPink.CompactCounts.Chart
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r) (Y : Subvariety B.X)
  (i x : B.X) (M : Mat (r*r))

def incidence (j : Fin B.n) (A : Vec B.n → B.X) : Set (Vec ((r*r)*(r*r)) × Vec B.n) :=
  {s | B.M.rep (A s.2) j ≠ 0 ∧ B.M.chart j (A s.2) = s.2 + B.M.chart j x ∧
    A s.2 ∈ (Y : Set B.X) ∧ Preserves (unpack (s.1 + pack M)) V.label (V.H i (A s.2))}

theorem setup (hx : x ∈ V.patch i) :
    ∃ (j : Fin B.n) (A : Vec B.n → B.X), B.M.rep x j ≠ 0 ∧ ZerosAt (incidence V Y i x M j A) 0 ∧
      B.M.Near x (fun y => B.M.rep y j ≠ 0 ∧ A (B.M.chart j y - B.M.chart j x) = y) := by
  obtain ⟨Q⟩ := B.smooth.2.exists_local_plot x
  have hj := (Q.recovers.self (mem_univ x)).1
  let m := (r*r)*(r*r)
  let a := B.M.chart Q.j x
  let v := fun t : Vec (B.n+m) => left t + a
  let w := fun t : Vec (B.n+m) => right t + pack M
  let A := fun z => Q.g (Q.q (z + a))
  let G := Q.g ∘ Q.q ∘ v
  have hv : AnalyticAt ℂ v 0 := (Segre.analyticAt_restrict _ _).add analyticAt_const
  have hw : AnalyticAt ℂ w 0 := (Segre.analyticAt_restrict _ _).add analyticAt_const
  have hv₀ : v 0 = a := zero_add a
  have hq : (Q.q ∘ v) 0 = 0 := (congrArg Q.q hv₀).trans Q.origin
  have h₀ : G 0 = x := (congrArg Q.g hq).trans Q.center
  have hg : B.M.Plot G := by
    have h : B.M.Plot (fun t => Q.g ((Q.q ∘ v) 0 + t)) := by simpa only [hq,zero_add] using Q.plot
    exact h.comp_at (Q.analytic.comp_of_eq hv hv₀)
  have hz := MarkedChart.zeros (V := V) (Y := Y) hg (by rw [h₀];exact hx) (j := Q.j) (by rw [h₀];exact hj) hv hw
  let C := fun s : Vec m × Vec B.n => Fin.append s.2 s.1
  have hc : AnalyticAt ℂ C 0 := by
    apply analyticAt_pi_iff.mpr
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro t
      simpa only [C,Fin.append_left] using
        (analyticAt_pi_iff.mp (analyticAt_snd : AnalyticAt ℂ (fun s : Vec m × Vec B.n => s.2) 0) t)
    · intro t
      simpa only [C,Fin.append_right] using
        (analyticAt_pi_iff.mp (analyticAt_fst : AnalyticAt ℂ (fun s : Vec m × Vec B.n => s.1) 0) t)
  have he : C 0 = 0 := by apply ext_vec <;> simp [C] <;> rfl
  refine ⟨Q.j,A,hj,(hz.preimage hc he).congr ?_,?_⟩
  · refine .of_forall fun t => ?_
    simp only [mem_preimage,MarkedChart.locus,mem_setOf_eq,G,Function.comp_apply,v,w,C,left_append,right_append,
      incidence,A,a]
    rfl
  exact Q.recovers.mono fun y hy => ⟨(hy (mem_univ y)).1, by
    simpa only [A,a,sub_add_cancel] using (hy (mem_univ y)).2⟩

end
end ZilberPink.Coordinates.HorizontalDimension.HitChart

/-! ## A full-dimensional incident sheet stays in the optimal member -/

namespace ZilberPink.Coordinates.HorizontalDimension.HitChart
open Set Filter EndHodge GradeProjection GradingProjector ComplexGerms
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r d : ℕ} {V : Variation B.M r} {Y W : Subvariety B.X}
  {i x : B.X} {M P : Mat (r*r)} {j : Fin B.n} {A : Vec B.n → B.X}

private theorem dim_const {n : ℕ} (p : Vec n) : DimAtMost (𝓝 (0 : Vec d)) (fun _ => p) 0 := by
  apply DimAtMost.of_directions analyticAt_const (finite_range p)
  have h : ArithmeticDerivation.directions (range p) p = ⊥ := by
    apply bot_unique
    rintro _ ⟨δ,hδ,rfl⟩
    exact funext fun t => hδ _ (mem_range_self t)
  exact .of_forall fun _ => by rw [h,finrank_bot]

theorem path_lands {u : Vec d} {g : Vec d → Vec B.n} (L : Vec B.n →L[ℂ] Vec d)
    (ho : W ∈ optima V.data.e (inside (Y : Set B.X))) (hw : A (g u) ∈ (W : Set B.X))
    (hr : ∀ Z ∈ RankSections.relative V Y, A (g u) ∈ (Z : Set B.X) → W ≤ Z)
    (hi : A (g u) ∈ V.patch i) (hP : FullAt V i (A (g u)) P)
    (hg : AnalyticAt ℂ g u)
    (he : ∀ᶠ t in 𝓝 u, L (g t) = t ∧ (pack P - pack M, g t) ∈ incidence V Y i x M j A)
    (hlo : sdim W ≤ d) : (d : ℤ) = sdim W ∧ ∀ᶠ t in 𝓝 u, A (g t) ∈ (W : Set B.X) := by
  let b := fun t : Vec d => t+u
  let f := A ∘ g ∘ b
  let R := fun _ : Vec d => P
  have hb : AnalyticAt ℂ b 0 := analyticAt_id.add analyticAt_const
  have hb₀ : b 0 = u := zero_add _
  have hf₀ : f 0 = A (g u) := congrArg (A ∘ g) hb₀
  have hh := (hb₀ ▸ hb.continuousAt.tendsto : Tendsto b (𝓝 0) (𝓝 u)).eventually he
  have hj : ∀ᶠ t in 𝓝 0, B.M.rep (f t) j ≠ 0 := hh.mono fun _ h => h.2.1
  have hval : ∀ᶠ t in 𝓝 0, B.M.chart j (f t) = g (b t) + B.M.chart j x := hh.mono fun _ h => h.2.2.1
  have ha : AnalyticAt ℂ (fun t => B.M.chart j (f t)) 0 :=
    ((hg.comp_of_eq hb hb₀).add analyticAt_const).congr (Filter.EventuallyEq.symm hval)
  have hf : B.M.Plot f := ⟨j,hj,ha⟩
  have hy : ∀ᶠ t in 𝓝 0, f t ∈ (Y : Set B.X) := hh.mono fun _ h => h.2.2.2.1
  have hp : ∀ᶠ t in 𝓝 0, Preserves (R t) V.label (V.H i (f t)) := by
    filter_upwards [hh] with t ht
    simpa only [R,f,Function.comp_apply,sub_add_cancel,unpack_pack] using ht.2.2.2.2
  let H := fun t => (B.M.chart j (f t), R t)
  let T := fun v : Vec B.n × Mat (r*r) => L (v.1 - B.M.chart j x) - u
  have hT : AnalyticAt ℂ T (H 0) := ((L.analyticAt _).comp
    (analyticAt_fst.sub analyticAt_const)).sub analyticAt_const
  have hH : AnalyticAt ℂ H 0 := ha.prod analyticAt_const
  have he' : T ∘ H =ᶠ[𝓝 0] id := by
    filter_upwards [hval,hh] with t ht ht'
    change L (B.M.chart j (f t) - B.M.chart j x) - u = t
    rw [ht,add_sub_cancel_right,ht'.1,show b t = t+u from rfl,add_sub_cancel_right]
  have hinj : Function.Injective (fderiv ℂ H 0) := by
    have h := ((hT.differentiableAt.hasFDerivAt.comp 0 hH.differentiableAt.hasFDerivAt).congr_of_eventuallyEq he'.symm).fderiv
    rw [fderiv_id] at h
    intro a b hab
    exact (DFunLike.congr_fun h a).trans ((congrArg (fderiv ℂ T (H 0)) hab).trans (DFunLike.congr_fun h b).symm)
  obtain ⟨Z,hZ⟩ := exists_locus hf
  rw [←hf₀] at hi hP hw hr
  obtain ⟨S,hS⟩ := hP hi
  have h := JointGraph.marked_cost hf hi (P := R) analyticAt_const hZ S hS hp (dim_const (pack P)) hj.self_of_nhds hinj
  have hzw := JointGraph.optimal_equal_of_cost ho hw hr (hZ.minimal _ Y.isClosed hy) hZ.lands.self_of_nhds (by omega)
  subst Z
  rw [Variation.source_defect_sdim] at h
  have hmono := V.domain_mono (show point (f 0) ≤ W from singleton_subset_iff.mpr hw)
  rw [V.domain_point] at hmono
  refine ⟨by omega,?_⟩
  have hh' : Tendsto (fun t : Vec d => t-u) (𝓝 u) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_id.sub (tendsto_const_nhds (x := u)) :
      Tendsto (fun t : Vec d => t-u) (𝓝 u) (𝓝 (u-u)))
  filter_upwards [hh'.eventually hZ.lands] with t ht
  simpa only [f,b,Function.comp_apply,sub_add_cancel] using ht

end
end ZilberPink.Coordinates.HorizontalDimension.HitChart

/-! ## Bounding member dimension by the number of free sheet coordinates -/

namespace ZilberPink.Coordinates.RankSections

open Set Filter Weierstrass
open scoped Topology
noncomputable section

variable {B : ModelObj} {I : Type} {W : I → Subvariety B.X} {L : Ultrafilter I}
    {M : ∀ i, Ultrafilter (Points (W i))} {p : ℕ} {a : I → Vec p}
    {S : Set (Vec p × Vec B.n)} {j : Fin B.n} {b : Vec B.n}

/-- At a fixed member the coefficients depend only on the free
coordinates. The monic equations therefore have finite fibers. -/
theorem sheet_dimension
    (T : Sheets (compound L M : Filter (Samples W)) (a ∘ Sigma.fst)
      (fun s => B.M.chart j (value s.2) - b) S)
    (hM : ∀ i, (M i : Filter (Points (W i))) ≤ _root_.residual (Points (W i)))
    (hv : Tendsto (fun s : Samples W => B.M.chart j (value s.2) - b) (compound L M) (𝓝 0))
    (hj : ∀ᶠ s in (compound L M : Filter (Samples W)), B.M.rep (value s.2) j ≠ 0) :
    ∀ᶠ i in (L : Filter I), sdim (W i) ≤ T.d := by
  let v := fun s : Samples W => B.M.chart j (value s.2) - b
  obtain ⟨m,c,_,hc,_,he⟩ := T.monic_coordinates hv
  let f (i : I) (z : Vec B.n) (k : Fin B.n) := monic (c (T.param (a i), T.free z)) (z k)
  have hf (i : I) (u : Vec T.d) : {z | T.free z = u ∧ f i z = 0}.Finite := by
    let Q := monicPoly (c (T.param (a i), u))
    have hQ : Q ≠ 0 := (monicPoly_degree _).1.ne_zero
    apply (Set.Finite.pi' (fun _ : Fin B.n => Polynomial.finite_setOf_isRoot hQ)).subset
    rintro z ⟨hu,hz⟩ k
    change Q.eval (z k) = 0
    simpa only [Q,eval_monicPoly,f,hu,Pi.zero_apply] using congrFun hz k
  have ht : Tendsto (T.free ∘ v) (compound L M) (𝓝 0) := by
    simpa only [map_zero] using (T.free.continuous.tendsto 0).comp hv
  have ha := (T.center.prodMk_nhds ht).eventually hc.eventually_analyticAt
  have hs : ∀ᶠ s in (compound L M : Filter (Samples W)),
      B.M.rep (value s.2) j ≠ 0 ∧ AnalyticAt ℂ (f s.1) (v s) ∧ f s.1 (v s) = 0 := by
    filter_upwards [hj,ha,T.lift,he] with s hs hc hp he
    refine ⟨hs,analyticAt_pi_iff.mpr (fun k => ?_),funext fun k => ?_⟩
    · have hb : AnalyticAt ℂ (fun z => (T.param (a s.1), T.free z)) (v s) :=
        analyticAt_const.prod (T.free.analyticAt _)
      exact ComplexGerms.Resolution.analytic_monic (hc.comp_of_eq hb rfl)
        (analyticAt_pi_iff.mp analyticAt_id k)
    have hh := he.self_of_nhds k
    rw [hp.2.1] at hh
    exact hh
  exact ((compound_iff L M).mp hs).mono fun i hi =>
    dimension_of_samples (hM i) j b T.free (f i) (hf i) hi

end
end ZilberPink.Coordinates.RankSections

/-! ## A common open projection along an ultrafilter of optimal members -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter EndHodge RankSections GradeProjection
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {I : Type} {r : ℕ} (V : Variation B.M r)
    (Y : Subvariety B.X) {W : I → Subvariety B.X}
    (L : Ultrafilter I) (N : ∀ i, Ultrafilter (Points (W i)))

theorem common_projection {x : B.X}
    (ho : ∀ i, W i ∈ optima V.data.e (inside (Y : Set B.X)))
    (hn : ∀ i, (N i : Filter _) ≤ _root_.residual (Points (W i)))
    (hx : Tendsto (fun s : Samples W => s.2.val) (compound L N : Filter _) (𝓝 (B.M.point x))) :
    ∃ (d : ℕ) (j : Fin B.n) (F : Vec B.n →L[ℂ] Vec d) (U : Set (Vec d)) (K : Set B.M.Points),
      IsOpen U ∧ U.Nonempty ∧ IsCompact K ∧ ∀ᶠ i in (L : Filter I), (d : ℤ) = sdim (W i) ∧
        ∀ u ∈ U, ∃ y ∈ (W i : Set B.X), B.M.rep y j ≠ 0 ∧ F (B.M.chart j y) = u ∧ B.M.point y ∈ K := by
  have hw : ∀ i, W i ≤ Y := fun i => (ho i).1
  obtain ⟨P,P₀,hlim,hP⟩ := convergent_projectors V L N hw hn hx
  obtain ⟨j,A,hj,hS,hrec⟩ := HitChart.setup V Y x x P₀ (V.covers x)
  let E := compound L N
  let v := fun s : Samples W => B.M.chart j (value s.2) - B.M.chart j x
  let a := fun i => pack (P i) - pack P₀
  have ha : Tendsto (a ∘ Sigma.fst) (E : Filter (Samples W)) (𝓝 0) := by
    have ht : Continuous (pack : Mat (r*r) → Vec ((r*r)*(r*r))) :=
      (unpackEquiv (r*r)).symm.toLinearMap.toContinuousLinearMap.continuous
    have h := ((ht.tendsto P₀).comp hlim).sub (tendsto_const_nhds (x := pack P₀))
    rw [sub_self] at h
    exact h.comp (compound_fst L N)
  have hv : Tendsto v (E : Filter (Samples W)) (𝓝 0) := by
    have ht : ContinuousAt (fun z : B.M.Points => B.M.chart j (B.M.value z)) (B.M.point x) :=
      B.M.continuousAt_chart hj
    have h := (ht.tendsto.comp hx).sub (tendsto_const_nhds (x := B.M.chart j x))
    change Tendsto v _ (𝓝 (B.M.chart j x - B.M.chart j x)) at h
    rw [sub_self] at h
    exact h
  have hA : ∀ᶠ s in (E : Filter (Samples W)), B.M.rep (value s.2) j ≠ 0 ∧ A (v s) = value s.2 :=
    hx.eventually ((B.M.eventually_point_iff x (fun z => B.M.rep (B.M.value z) j ≠ 0 ∧
      A (B.M.chart j (B.M.value z) - B.M.chart j x) = B.M.value z)).mpr hrec)
  have hs : ∀ᶠ s in (E : Filter (Samples W)), (a s.1,v s) ∈ HitChart.incidence V Y x x P₀ j A := by
    filter_upwards [hA,hP] with s hs hp
    obtain ⟨Q,hQ⟩ := hp.2 hp.1
    change B.M.rep (A (v s)) j ≠ 0 ∧ B.M.chart j (A (v s)) = v s + B.M.chart j x ∧
      A (v s) ∈ (Y : Set B.X) ∧ Preserves (unpack (a s.1 + pack P₀)) V.label (V.H x (A (v s)))
    rw [hs.2,show a s.1 + pack P₀ = pack (P s.1) from sub_add_cancel ..,unpack_pack,hQ]
    exact ⟨hs.1,(sub_add_cancel ..).symm,hw _ s.2.property,(full_incidence hp.1 Q).2.2.2⟩
  obtain ⟨T⟩ := Weierstrass.hasSheets B.n E (a ∘ Sigma.fst) v ha hv hS hs
  have hd := sheet_dimension T hn hv (hA.mono fun _ h => h.1)
  have hr : ∀ᶠ s in (E : Filter (Samples W)), ∀ Z ∈ relative V Y, value s.2 ∈ (Z : Set B.X) → W s.1 ≤ Z :=
    (compound_iff L N).mpr (.of_forall fun i => hn i (residual_minimal (W := W i) (countable_relative V Y)))
  have hg : ∀ᶠ s in (E : Filter (Samples W)), (T.d : ℤ) = sdim (W s.1) ∧
      ∀ᶠ u in 𝓝 (T.free (v s)), ∃ y ∈ (W s.1 : Set B.X),
        B.M.rep y j ≠ 0 ∧ B.M.chart j y = T.path s u + B.M.chart j x := by
    filter_upwards [hA,hP,hr,T.lift,(compound_fst L N).eventually hd] with s hs hp hr ht hd
    have eq : A (T.path s (T.free (v s))) = value s.2 := (congrArg A ht.2.1).trans hs.2
    have h := HitChart.path_lands (j := j) (A := A) (i := x) (x := x) (M := P₀) (P := P s.1)
      (g := T.path s) (u := T.free (v s)) T.free (ho s.1) (by rw [eq];exact s.2.property)
        (by rw [eq];exact hr) (by rw [eq];exact hp.1) (by rw [eq];exact hp.2) ht.1 ht.2.2 hd
    refine ⟨h.1,?_⟩
    filter_upwards [h.2,ht.2.2] with u hu ht'
    exact ⟨_,hu,ht'.2.1,ht'.2.2.1⟩
  obtain ⟨U,hU,hu,K,hK,hC⟩ := T.compact_slice (W := fun s => W s.1) hv hj (hg.mono fun _ h => h.2)
  refine ⟨T.d,j,T.free,U,K,hU,hu,hK,?_⟩
  filter_upwards [(compound_iff L N).mp (hg.and hC)] with i hi
  obtain ⟨w,hw,hc⟩ := hi.exists
  exact ⟨hw.1,hc⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Subpower counts for subvarieties meeting a compact set

Each member need only pass through the compact set. The points used
for counting may lie in a different compact set. A common projection
allows one generic cut locally along an ultrafilter of members.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter RankSections RationalAdvance
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {K : Set B.M.Points}

/-- Members containing at least one classical point in the specified set. -/
def meeting (K : Set B.M.Points) (A : Set (Subvariety B.X)) :=
  {W ∈ A | ∃ x ∈ (W : Set B.X), B.M.point x ∈ K}

/-- Source-optimal subvarieties of any dimension meeting a compact set,
counted by the Lie denominator. -/
theorem compact_meeting_optima (Y : Subvariety B.X) (hK : IsCompact K) :
    SubpowerCount (meeting K (optima V.data.e (inside (Y : Set B.X)))) (lieDenominator V) := by
  let A := meeting K (optima V.data.e (inside (Y : Set B.X)))
  let W := fun i : A => i.val
  have ho (i : A) : W i ∈ optima V.data.e (inside (Y : Set B.X)) := i.property.1
  choose z hz hk using fun i : A => i.property.2
  let w := fun i : A => (⟨B.M.point (z i),hz i⟩ : Points (W i))
  choose N hn hr using fun i : A => exists_general_filter (w i)
  apply SubpowerCount.of_ultra
  intro L
  have hm : ∀ᶠ i in (L : Filter A), (w i).val ∈ K := .of_forall hk
  obtain ⟨x,_,hx⟩ := hK.ultrafilter_le_nhds (L.map (fun i => (w i).val)) (le_principal_iff.mpr hm)
  obtain ⟨d,j,F,U,K',hu,hne,hk,h⟩ :=
    common_projection V Y L N (x := B.M.value x) ho hr (compound_limit L N hn hx)
  let D := {i | CoversOpen K' j F U (W i)}
  have hd : D ∈ (L : Filter A) := h.mono fun _ h => ⟨h.1.symm,h.2⟩
  refine ⟨D,hd,compact_projection_count V Y (j := j) (L := F) hk hu hne ?_ ?_⟩
  · rintro _ ⟨i,_,rfl⟩
    exact ho i
  rintro _ ⟨i,hi,rfl⟩
  exact hi

/-- The input may be any Zariski-closed subset, including a reducible one. -/
theorem compact_meeting_optima_closed {D : Set B.X} (hD : IsClosed D) (hK : IsCompact K) :
    SubpowerCount (meeting K (optima V.data.e (inside D))) (lieDenominator V) := by
  letI := B.M.noetherian
  refine SubpowerCount.of_finite_cover (finite_maximalMembers_inside hD)
    (fun Y => meeting K (optima V.data.e (inside (Y : Set B.X)))) (lieDenominator V)
    (fun Y _ => compact_meeting_optima V Y hK) Function.injective_id.injOn ?_
  rintro W ⟨hw,hk⟩
  obtain ⟨Y,hy,hle⟩ := exists_maximal_inside hD hw.1
  exact ⟨Y,hy,⟨⟨hle,fun T ht hl => hw.2 T (Subset.trans ht hy.1) hl⟩,hk⟩,le_rfl⟩

/-- Count all maximal atypical members meeting the compact set, including
the ones arising from singular period values, for a proper period map. -/
theorem compact_meeting_maximal_atypical {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) (hK : IsCompact K) :
    SubpowerCount (meeting K (maximalMembers (BKU.atypical V hg))) (lieDenominator V) := by
  let A := {W : Subvariety B.X | ∃ x ∈ (W : Set B.X), B.M.point x ∈ K}
  have he (S : Set (Subvariety B.X)) : meeting K S = A ∩ S := inter_comm S A
  rw [he]
  apply subpower_atypical_of_optima V hg hl hp
  intro Y
  rw [← he]
  exact compact_meeting_optima V Y hK

end
end ZilberPink.Coordinates.HorizontalDimension
