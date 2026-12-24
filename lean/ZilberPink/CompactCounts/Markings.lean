import ZilberPink.CompactCounts.Incidence
import ZilberPink.PeriodBounds.SurfaceArcs

/-!
# Joint incidence in a fixed marking

One constant transition on an overlap transports the full projector
at the center and the parabolic incidence along the germ.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.JointGraph

open Matrix GradeProjection EndHodge GradingProjector Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r d q : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}
  {i x : B.X} {j : Fin B.n} {g : Vec d → B.X} {P : Vec d → Mat (r*r)}

private theorem action_transport (E : RationalChange r) (T : Mat (r*r)) (X : Mat r) :
    GradeProjection.action (E.endChange.act T) (E.act X) = E.act (GradeProjection.action T X) := by
  let J := E.endChange
  have he (v : Vec (r*r)) : unpack (J.l.mulVec v) = E.act (unpack v) := by
    change unpack ((pair E.l E.l⁻¹).mulVec v) = _
    rw [unpack_mulVec, inv_eq_right_inv E.lv]
    rfl
  have hX : pack (E.act X) = J.l.mulVec (pack X) := by
    rw [← pack_unpack (J.l.mulVec _), he, unpack_pack]
  change unpack ((J.l * T * J.v).mulVec (pack (E.act X))) = E.act (unpack (T.mulVec (pack X)))
  rw [hX, mulVec_mulVec, mul_assoc, J.vl, mul_one, ← mulVec_mulVec, he]

private theorem projector_transport (hx : x ∈ V.patch i)
    (S : Projector (form (V.Q i)) (subspace (V.chartLieSpace hx))) :
    (V.transition (V.covers x) hx).endChange.act S.val = (V.gradingProjector x).val := by
  let E := V.transition (V.covers x) hx
  have hg : E.act '' V.markedGroup i x = V.markedGroup x x :=
    E.pointGroup_eq (V.compatibility _ _ _ (V.covers x) hx)
  have hl : E.act '' (V.chartLieSpace hx : Set (Mat r)) = (V.pointLieSpace x : Set (Mat r)) := by
    have hb : MapsTo E.reverse.act (V.markedGroup x x) (V.markedGroup i x) := by
      rw [← hg]
      rintro _ ⟨T, hT, rfl⟩
      rwa [E.reverse_act]
    refine subset_antisymm (image_subset_iff.mpr (E.maps_lie (image_subset_iff.mp hg.le))) ?_
    exact fun T hT => ⟨_, E.reverse.maps_lie hb hT, E.act_reverse T⟩
  have hB := V.polarized x x (V.covers x)
  obtain ⟨S', hs, _⟩ := S.exists_marked (V.transition_integral (V.covers x) hx)
    (V.polarized i x hx).nondegenerate hB.nondegenerate (V.isometry _ _ _ (V.covers x) hx) hl
  rw [← hs, S'.unique (V.gradingProjector x) (EndHodge.polarized hB)]

private theorem preserves_transport (hx : x ∈ V.patch i) :
    B.M.Near x (fun y => ∀ T : Mat (r*r), Preserves T V.label (V.H i y) →
      Preserves ((V.transition (V.covers x) hx).endChange.act T) V.label (V.H x y)) := by
  let E := V.transition (V.covers x) hx
  have h := (V.openPatch _ _ (V.covers x)).and
    ((V.openPatch _ _ hx).and (V.locallyConstant _ _ _ (V.covers x) hx))
  refine h.mono fun y hy T ht X hX => ?_
  have he : V.transition hy.1 hy.2.1 = E :=
    RationalChange.eq_of_left_eq (congrArg (fun T => T.map (Int.castRingHom ℂ)) hy.2.2)
  have hs := V.transition_step hy.1 hy.2.1
  rw [he] at hs
  have hr := E.reverse.maps_parabolic (fun p => E.reverse_image (hs p)) hX
  rw [← E.act_reverse X, action_transport]
  exact E.maps_parabolic hs (ht _ hr)

private theorem dependence_transport (hdep : DimAtMost (𝓝 0) (pack ∘ P) q)
    (J : RationalChange (r*r)) : DimAtMost (𝓝 0) (pack ∘ J.act ∘ P) q := by
  let e := unpackEquiv (r*r)
  let L := e.symm.toLinearMap.comp ((sandwich J.l J.v).comp e.toLinearMap)
  have h : L ∘ pack ∘ P = pack ∘ J.act ∘ P := by
    funext t
    change pack (J.act (unpack (pack (P t)))) = _
    rw [unpack_pack]
    rfl
  exact h ▸ hdep.linearMap L

private def joint (g : Vec d → B.X) (P : Vec d → Mat (r*r)) (t : Vec d) : (base B r).X :=
  ⟨g t, PeriodAffine.into (pack (P t))⟩

private theorem operator_joint (g : Vec d → B.X) (P : Vec d → Mat (r*r)) (t : Vec d) :
    operator (joint (B := B) g P t) = P t := by
  change unpack (PeriodAffine.coords ((PeriodAffine.model _).point (PeriodAffine.into (pack (P t))))) = _
  rw [PeriodAffine.coords_into, unpack_pack]

/-- One row and one column of the Segre chart recover the original
pair after reversing the fixed linear change of matrix coordinates. -/
private theorem joint_immersive (hg : B.M.Plot g) (hP : AnalyticAt ℂ P 0)
    (J : RationalChange (r*r)) (hj : B.M.rep (g 0) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (g t), P t)) 0)) :
    let k := joint (B := B) g (J.act ∘ P)
    (base B r).M.Plot k ∧ Immersive (B := base B r) k := by
  intro k
  let n := (r*r)*(r*r)
  let j₀ : Fin (n+1) := 0
  let u := Segre.index j j₀
  let M := (parameters r).M
  let F : Vec d → Vec (B.n*(n+1)) := (base B r).M.chart u ∘ k
  have h := hg.eventually_of_near (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)
  have h₀ (t) : M.rep (k t).snd j₀ ≠ 0 := AffinePrincipal.nonzero _ _
  have hu : ∀ᶠ t in 𝓝 0, (base B r).M.rep (k t) u ≠ 0 :=
    h.mono fun t ht => (B.M.segre_nonzero_iff M).mpr ⟨ht,h₀ t⟩
  have he (t) : M.chart j₀ (k t).snd = Fin.cons 1 (pack (J.act (P t))) := PeriodAffine.chart_into _
  let e := unpackEquiv (r*r)
  let A := (e.symm.toLinearMap.comp (sandwich J.l J.v)).toContinuousLinearMap
  have ha : AnalyticAt ℂ (fun t => pack (J.act (P t))) 0 := (A.analyticAt _).comp hP
  have hs : AnalyticAt ℂ (fun t => M.chart j₀ (k t).snd) 0 := by
    simp_rw [he]
    refine analyticAt_pi_iff.mpr fun i => Fin.cases ?_ (fun l => ?_) i
    · simpa only [Fin.cons_zero] using (analyticAt_const : AnalyticAt ℂ (fun _ : Vec d => (1:ℂ)) 0)
    simpa only [Fin.cons_succ] using analyticAt_pi_iff.mp ha l
  have hf : AnalyticAt ℂ F 0 := (Segre.analyticAt_tensor (hg.analytic_chart hj) hs).congr
    (.of_forall fun t => (B.M.segre_chart M (k t) j j₀).symm)
  refine ⟨⟨u,hu,hf⟩,u,hu.self_of_nhds,?_⟩
  let L := ((sandwich J.reverse.l J.reverse.v).comp e.toLinearMap).toContinuousLinearMap
  let C : Vec (B.n*(n+1)) → Vec B.n × Mat (r*r) :=
    fun v => (Segre.col j₀ v, L (Fin.tail (Segre.row j v)))
  have hc : AnalyticAt ℂ C (F 0) :=
    (Segre.analyticAt_restrict (fun i => Segre.index i j₀) _).prod
      ((L.analyticAt _).comp (Segre.analyticAt_restrict (fun i : Fin n => Segre.index j i.succ) _))
  have hrec : C ∘ F =ᶠ[𝓝 0] fun t => (B.M.chart j (g t), P t) := by
    filter_upwards [h] with t ht
    refine Prod.ext (B.M.segre_chart_col M (h₀ t)) ?_
    have hr : Segre.row j (F t) = Fin.cons 1 (pack (J.act (P t))) :=
      (B.M.segre_chart_row M (u := k t) (j := j₀) ht).trans (he t)
    change L (Fin.tail (Segre.row j (F t))) = P t
    rw [hr, Fin.tail_cons]
    change J.reverse.act (unpack (pack (J.act (P t)))) = _
    rw [unpack_pack, J.reverse_act]
  have hder := (hc.differentiableAt.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    hrec.symm
  intro a b hab
  exact hd ((DFunLike.congr_fun hder.fderiv a).trans
    ((congrArg (fderiv ℂ C (F 0)) hab).trans (DFunLike.congr_fun hder.fderiv b).symm))

/-- A moving base germ with an immersive joint plot has strictly
smaller dimension than the algebraic bound on the matrix coordinates. -/
theorem marked_incidence_germ (hg : B.M.Plot g) (hi : g 0 ∈ V.patch i) (hP : AnalyticAt ℂ P 0)
    (hy : ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set B.X))
    (ho : point (g 0) ∈ optima V.data.e (inside (Y : Set B.X)))
    (S : Projector (form (V.Q i)) (subspace (V.chartLieSpace hi))) (he : P 0 = S.val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (P t) V.label (V.H i (g t)))
    (hdep : DimAtMost (𝓝 0) (pack ∘ P) q) (hm : ¬ ∀ᶠ t in 𝓝 0, g t = g 0)
    (hj : B.M.rep (g 0) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (g t), P t)) 0)) : d < q := by
  let J := (V.transition (V.covers (g 0)) hi).endChange
  let k := joint (B := B) g (J.act ∘ P)
  obtain ⟨hk,hI⟩ := joint_immersive hg hP J hj hd
  have hM (t) : operator (k t) = J.act (P t) := operator_joint (B := B) g (J.act ∘ P) t
  apply incidence_germ (B := B) (V := V) (Y := Y) (g := k) hk hI hy ho _ _ _ hm
  · rw [hM,he]
    exact projector_transport hi S
  · filter_upwards [hp, hg.eventually_of_near (preserves_transport hi)] with t ht h
    rw [hM]
    exact h _ ht
  simp_rw [hM]
  exact dependence_transport hdep J

end
end ZilberPink.Coordinates.HorizontalDimension.JointGraph

/-! ## Extending closed incidence from samples to analytic plots -/

namespace ZilberPink.Coordinates.HorizontalDimension
open EndHodge Set Filter Module GradeProjection
open scoped Topology Matrix.Norms.Elementwise
open private closed_eval from ZilberPink.PeriodBounds.Forms
noncomputable section
variable {B : ModelObj} {r d n q : ℕ} {k : Vec d → B.X}
  {l : Filter (Vec d)} {Z : Subvariety B.X}

theorem DimAtMost.of_dense_sample {f : B.X → Vec n} (h : DimAtMost l (f ∘ k) q)
    (hz : Locus k Z) (hd : ∀ S ∈ l, (Z : Set B.X) ⊆ closure (k '' S))
    (hr : ∀ j, Scalar B (fun y => f y j)) : DimAtMost (𝓝 0) (f ∘ k) q := by
  obtain ⟨U,hU,b,hb⟩ := h
  refine ⟨k ⁻¹' (Z : Set B.X),hz.lands,b,fun J hJ => ?_⟩
  obtain ⟨P,hp,hb,hv,h⟩ := hb J hJ
  refine ⟨P,hp,hb,hv,fun t => ?_⟩
  have hi : k '' U ⊆ {y | MvPolynomial.eval (f y) P = 0} := by
    rintro _ ⟨s,hs,rfl⟩
    exact h ⟨s,hs⟩
  exact closure_minimal hi (closed_eval f hr P) (hd U hU t.property)

private theorem constant_of_zero_rank (hk : B.M.Plot k)
    (h : ∀ j, B.M.rep (k 0) j ≠ 0 →
      ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (B.M.chart j ∘ k) t).toLinearMap.range < 1) :
    ∀ᶠ t in 𝓝 0, k t = k 0 := by
  obtain ⟨j,hj,ha⟩ := hk
  have he : ∀ᶠ t in 𝓝 0, fderiv ℂ (B.M.chart j ∘ k) t = 0 := by
    filter_upwards [h j hj.self_of_nhds] with t ht
    have hz := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp ht)
    ext x i
    exact congrFun (hz.le (LinearMap.mem_range_self _ x)) i
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and he)
  filter_upwards [hj, Metric.ball_mem_nhds 0 hε] with t ht hu
  refine B.M.eq_of_chart_eq ht hj.self_of_nhds ?_
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hut => (he hut).1.differentiableAt.differentiableWithinAt) (fun _ hut => (he hut).2)
    hu (Metric.mem_ball_self hε)

open JointGraph in
theorem sample_incidence {V : Variation B.M r} {Y : Subvariety B.X} {x : B.X}
    {G : Ultrafilter (B.M.Points × Mat (r*r))}
    (hG : (G : Filter _) ≤ 𝓝 (B.M.point x, (V.gradingProjector x).val))
    (ho : point x ∈ optima V.data.e (inside (Y : Set B.X)))
    (hp : ∀ᶠ z in (G : Filter (B.M.Points × Mat (r*r))),
      B.M.value z.1 ∈ (Y : Set B.X) ∧ Preserves z.2 V.label (V.H x (B.M.value z.1)))
    (hd : DimAtMost (G : Filter (B.M.Points × Mat (r*r))) (fun z => pack z.2) 1) :
    ∀ᶠ z in (G : Filter (B.M.Points × Mat (r*r))), B.M.value z.1 = x := by
  obtain ⟨e,k,F,W,hF,hmap,hx,hP,hk,hw,hs,hf,hn⟩ := lift_sample V hG
  let a := fun t => (B.M.point (project (k t)), projector (k t))
  have ht : Tendsto a F G := hmap.le
  have h : ∀ᶠ t in (F : Filter (Vec e)), project (k t) ∈ (Y : Set B.X) ∧
      Preserves (projector (k t)) V.label (V.H x (project (k t))) := ht.eventually hp
  have hl {T : Set (space B r).X} (hT : IsClosed T) (hl : ∀ᶠ t in (F : Filter (Vec e)), k t ∈ T) :
      ∀ᶠ t in 𝓝 0, k t ∈ T := hw.lands.mono fun _ hu =>
        closure_minimal (image_subset_iff.mpr Subset.rfl) hT (hs _ hl hu)
  have hy := hl (Y.isClosed.preimage (regular B r).continuous) (h.mono fun _ hz => hz.1)
  have hm := preserves_closed V.label (regular_projector B r) (regular_matrix B r) SolutionGraph.unit
  have hpres : ∀ᶠ t in (F : Filter (Vec e)), Preserves (projector (k t)) V.label (matrix (k t)) := by
    filter_upwards [h, hF hf] with t ht hf
    change ∀ j, step V.label (matrix (k t)) j = step V.label (V.H (project (k 0)) (project (k t))) j at hf
    rw [hx] at hf
    rw [Preserves, parabolicSpace_eq_of_step_eq hf]
    exact ht.2
  have hp' : ∀ᶠ t in 𝓝 0, Preserves (projector (k t)) V.label (V.H (project (k 0)) (project (k t))) := by
    filter_upwards [hl hm hpres, hf] with t hp hf
    change ∀ j, step V.label (matrix (k t)) j = step V.label (V.H (project (k 0)) (project (k t))) j at hf
    rw [Preserves, ← parabolicSpace_eq_of_step_eq hf]
    exact hp
  have hd' := DimAtMost.precomp hd ht
  have hb := DimAtMost.of_dense_sample (B := space B r) (f := fun y => pack (projector y))
    hd' hw hs (fun i => regular_projector B r _ _)
  rw [← hx] at hn hP ho
  have hc : ∀ᶠ t in 𝓝 0, project (k t) = project (k 0) := by
    by_contra hh
    have he := constant_of_zero_rank (B := space B r) hk fun j hj =>
      incidence_rank (V := V) hk hw hf hn hb hp' hy ho hP hh hj
    exact hh (he.mono fun _ h => congrArg project h)
  rw [← hmap, eventually_map]
  exact (hc.filter_mono hF).mono fun _ he => he.trans hx

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Local exclusion using only preservation of the flag parabolic

Away from the optimal center the operators need not be point
projectors, have Lie image, fix the grading, or even be real.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter EndHodge GradeProjection
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {x : B.X} {Y : Subvariety B.X}

theorem complex_exclusion (ho : point x ∈ optima V.data.e (inside (Y : Set B.X)))
    {D : Set (Mat (r*r))} (hD : CurveParameters D) :
    ∀ᶠ z in 𝓝 (B.M.point x, (V.gradingProjector x).val),
      B.M.value z.1 ∈ (Y : Set B.X) → z.2 ∈ D →
      Preserves z.2 V.label (V.H x (B.M.value z.1)) → B.M.value z.1 = x := by
  classical
  let L := 𝓝 (B.M.point x, (V.gradingProjector x).val)
  let S := {z : B.M.Points × Mat (r*r) | B.M.value z.1 ∈ (Y : Set B.X) ∧ z.2 ∈ D ∧
    Preserves z.2 V.label (V.H x (B.M.value z.1)) ∧ B.M.value z.1 ≠ x}
  by_contra! h
  haveI : (L ⊓ principal S).NeBot := frequently_iff_neBot.mp h
  let G := Ultrafilter.of (L ⊓ principal S)
  have hG : (G : Filter _) ≤ L := (Ultrafilter.of_le _).trans inf_le_left
  have hS : ∀ᶠ z in (G : Filter (B.M.Points × Mat (r*r))), z ∈ S :=
    le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)
  have hd : DimAtMost (G : Filter (B.M.Points × Mat (r*r))) (fun z => pack z.2) 1 := by
    obtain ⟨b,hb⟩ := hD
    refine ⟨S,hS,b,fun J hJ => ?_⟩
    obtain ⟨p,hp,hdeg,hv,he⟩ := hb J hJ
    exact ⟨p,hp,hdeg,hv,fun z => he ⟨z.val.2,z.property.2.1⟩⟩
  obtain ⟨_,hs,he⟩ := (hS.and (sample_incidence hG ho (hS.mono fun _ h => ⟨h.1,h.2.2.1⟩) hd)).exists
  exact hs.2.2.2 he

end
end ZilberPink.Coordinates.HorizontalDimension
