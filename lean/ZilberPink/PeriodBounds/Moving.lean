import ZilberPink.MarkedFlagSteps
import ZilberPink.PeriodBounds.Loci
import ZilberPink.PointBounds.Monodromy

/-!
# The moving rank along a connected family of gradings

When the grading is constant modulo monodromy, each torus lies
in the generic group. The ranks of the generic and monodromy Lie
algebras are therefore constant along the family.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Matrix
noncomputable section

variable {r : ℕ} {B : ModelObj}

private theorem rank_constant_of_normalizes {E : Type*} [TopologicalSpace E]
    {U : Set E} {w : ℤ} {a : Fin r → ℤ} {D : E → Mat r} (R : Submodule ℂ (Mat r))
    (hc : IsPreconnected U) (hd : ∀ t ∈ U, (D t).det ≠ 0) (ha : ContinuousTorus w a D U)
    (hn : ∀ t ∈ U, hodgeTorus w a (D t) ⊆ normalizer R) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    Filtered.rank (parabolicSpace a (D x)) R = Filtered.rank (parabolicSpace a (D y)) R := by
  obtain ⟨A⟩ := exists_weights a
  rw [← negative_ker (w := w) A (hd x hx), ← negative_ker (w := w) A (hd y hy)]
  refine rank_constant_of_projection R (fun t => negative w (D t) A) hc
    (fun t ht => negative_idempotent w (D t) A (isUnit_iff_ne_zero.mpr (hd t ht)))
    ?_ (negative_continuous A ha) hx hy
  intro t ht X hX
  rw [negative_apply]
  refine R.sum_mem fun k _ => R.smul_mem _ ?_
  have h := (hn t ht (torusOperator_mem w a (D t) (hd t ht) (A.valid k))).2 X hX
  rw [torusOperator_inverse w a (hd t ht) (A.valid k)] at h
  exact h

/-- Compare the generic rank loss with the loss inside monodromy even when
the chosen flag has no specified generic-group representative. -/
theorem moving_rank (W : Variation B.M r) (s : B.X) {E : Type*} [TopologicalSpace E]
    {U : Set E} {D : E → Mat r} {o t : E}
    (hc : IsPreconnected U) (ho : o ∈ U) (ht : t ∈ U)
    (hd : ∀ t ∈ U, (D t).det ≠ 0) (hs : ∀ p, step W.label (D t) p = step W.label (W.H s s) p)
    (hct : ContinuousTorus W.weight W.label D U)
    (hsub : ∀ t ∈ U, grade W.weight W.label (D t) - grade W.weight W.label (W.H s s) ∈
      lieSpace (W.rational_algebraicMonodromy s))
    (K : Submodule ℂ (Mat r)) (hr : RationalSpace K) (hk : GradingLie.Closed K)
    (hm : grade W.weight W.label (D o) ∈ K) (K' : Submodule ℂ (Mat r)) (hle : K ≤ K') :
    Filtered.rank (parabolicSpace W.label (D o)) (K' ⊓ lieSpace (W.rational_algebraicMonodromy s)) +
      W.data.a (whole B.X) ≤ W.monodromyOrbitRank s + Filtered.rank (parabolicSpace W.label (D o)) K' := by
  let G := W.rational_genericGroup B.smooth s
  let H := W.rational_algebraicMonodromy s
  have hb := (W.polarized s s (W.covers s)).basis
  have hu : lieSpace H ≤ lieSpace G := W.lie_algebraicMonodromy_le B.smooth s
  have hn := W.normalMonodromy_smooth B.smooth s
  have hz := (G.grade_mem_iff hb hb (W.torus_subset_genericGroup s)).mpr
    (pointGroup_le _ _ _ G (W.torus_subset_genericGroup s))
  have hy (z) (h : z ∈ U) : grade W.weight W.label (D z) ∈ lieSpace G := by
    simpa only [sub_add_cancel] using (lieSpace G).add_mem (hu (hsub z h)) hz
  have htor (z) (h : z ∈ U) : hodgeTorus W.weight W.label (D z) ⊆ W.genericGroup s :=
    (torus_le_pointGroup ..).trans ((G.grade_mem_iff (hd z h) hb (W.torus_subset_genericGroup s)).mp (hy z h))
  let F := parabolicSpace W.label (D o)
  have hG : Filtered.rank F (lieSpace G) = W.data.a (whole B.X) := by
    rw [W.domain_eq_generic_rank s, ← parabolicSpace_eq_of_step_eq hs]
    exact orbit_constant hc hct hd G htor ho ht
  have hH : Filtered.rank F (lieSpace H) = W.monodromyOrbitRank s := by
    have he := rank_constant_of_normalizes (lieSpace H) hc hd hct
      (fun z h _ hX => H.groupNormalizer_le (hn (htor z h hX))) ho ht
    rw [parabolicSpace_eq_of_step_eq hs] at he
    exact he
  let J := K ⊓ lieSpace G
  let L := J ⊔ lieSpace H
  have hy' : grade W.weight W.label (D o) ∈ L := Submodule.mem_sup_left (show _ ∈ J from ⟨hm, hy o ho⟩)
  have hz' : grade W.weight W.label (W.H s s) ∈ L := by
    simpa using L.sub_mem hy' (Submodule.mem_sup_right (hsub o ho))
  have hrat : RationalSpace L := by
    intro σ X hX
    obtain ⟨A,hA,C,hC,rfl⟩ := Submodule.mem_sup.mp hX
    exact Submodule.mem_sup.mpr ⟨_,⟨hr σ _ hA.1,G.map_mem_lie σ hA.2⟩,_,H.map_mem_lie σ hC,by ext; simp⟩
  have hclosed : GradingLie.Closed L := by
    intro X hX Y hY
    obtain ⟨A,hA,P,hP,rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨C,hC,Q,hQ,rfl⟩ := Submodule.mem_sup.mp hY
    have hh : A*C-C*A ∈ J := ⟨hk _ hA.1 _ hC.1,G.commutator_mem_lie hA.2 hC.2⟩
    have h₁ := W.monodromy_bracket_mem s hn hA.2 hQ
    have h₂ := W.monodromy_bracket_mem s hn hC.2 hP
    have h₃ := H.commutator_mem_lie hP hQ
    refine Submodule.mem_sup.mpr ⟨_,hh,_,(lieSpace H).add_mem ((lieSpace H).sub_mem h₁ h₂) h₃,?_⟩
    simp only [mul_add,add_mul]
    abel
  have hl := (torus_le_pointGroup ..).trans (GradingLie.point_normalizes hb hrat hclosed hz')
  have hL := W.generic_normalizes_of_monodromy s hrat le_sup_right (sup_le inf_le_right hu) hl
  have hdom : Filtered.rank F (lieSpace G) ≤ Filtered.rank F (K' ⊔ lieSpace H) :=
    (filtered_rank_le_of_normalizes_grading G (hd o ho) (hy o ho) hL hy').trans
      (Filtered.rank_mono F (sup_le_sup_right (inf_le_left.trans hle) _))
  have hi := Filtered.rank_submodular F K' (lieSpace H)
  rw [hG] at hdom
  rw [hH] at hi
  exact (add_le_add_right hdom _).trans (by rw [add_comm,add_comm (W.monodromyOrbitRank s)]; exact hi)

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Moving rank on a plot through a singular point

Work on a smooth patch away from the center. In a common marking
the grading stays in a translate of the monodromy Lie algebra.
Real analytic continuation gives the same containment at the
center, where the algebraic locus need not be smooth.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Set Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r e : ℕ} {g : Vec e → B.X} {Y : Subvariety B.X}

private theorem continue_mem {U : Set (Vec e)} (hc : IsPreconnected U) {s : Vec e} (hs : s ∈ U)
    {f : Vec e → Mat r} (hf : AnalyticOnNhd ℝ f U) (L : Submodule ℂ (Mat r))
    (h : ∀ᶠ t in 𝓝 s, f t ∈ L) : ∀ t ∈ U, f t ∈ L := by
  let R := ((L.subtype.comp L.subtype.leftInverse).restrictScalars ℝ).toContinuousLinearMap
  have hh : R ∘ f =ᶠ[𝓝 s] f := h.mono fun t ht =>
    congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj L.ker_subtype ⟨f t, ht⟩)
  have ha : AnalyticOnNhd ℝ (R ∘ f) U := fun t ht => (R.analyticAt _).comp (hf t ht)
  intro t ht
  rw [← ha.eqOn_of_preconnected_of_eventuallyEq hf hc hs hh ht]
  exact (L.subtype.leftInverse (f t)).property

private theorem arc_on_patch (V : Variation B.M r) (P : Patch B Y) {U : Set (Vec e)}
    (hu : U ∈ 𝓝 0) (hc : IsPreconnected U) (hp : ∀ t ∈ U, B.M.Plot (fun w => g (t+w)))
    (hm : ∀ t ∈ U, g t ∈ V.patch (g 0)) (hy : Locus g Y) :
    let W := V.pullback P.piece.regular
    ∃ s ∈ U, ∃ (b : P.piece.B.X) (E : RationalChange r),
      (∀ p, E.l.mulVec '' step V.label (V.H (g 0) (g s)) p = step W.label (W.H b b) p) ∧
      ∀ t ∈ U, E.act (grade V.weight V.label (V.H (g 0) (g t))) - grade W.weight W.label (W.H b b) ∈
        lieSpace (W.rational_algebraicMonodromy b) := by
  classical
  intro W
  have hU : ∃ᶠ s in 𝓝 0, g s ∈ P.U := by
    intro h
    obtain ⟨x, hx, hy'⟩ := P.nonempty
    exact hy.minimal _ P.isOpen.isClosed_compl h hy' hx
  obtain ⟨s, hs, ht, hl⟩ := (hU.and_eventually ((show ∀ᶠ t in 𝓝 0, t ∈ U from hu).and
    hy.lands.eventually_nhds)).exists
  let b : P.piece.B.X := ⟨g s, hs, hl.self_of_nhds⟩
  let x := g 0
  let y := g s
  let E := V.transition (V.covers y) (hm s ht)
  refine ⟨s, ht, b, E, V.transition_step (V.covers y) (hm s ht), ?_⟩
  let D := fun t => grade V.weight V.label (V.H x (g t))
  have ha : AnalyticOnNhd ℝ D U := fun t h =>
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => V.grade_analyticOnNhd hp hm i j t h
  let R := ((sandwich E.l E.v).restrictScalars ℝ).toContinuousLinearMap
  apply continue_mem hc ht (fun t h => ((R.analyticAt _).comp (ha t h)).sub analyticAt_const)
  have hnear {p : B.X → Prop} (h : B.M.Near y p) : ∀ᶠ t in 𝓝 s, p (g t) := by
    have h' := (hp s ht).eventually_of_near (by simpa [y] using h)
    have he : Tendsto (fun t => t - s) (𝓝 s) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const : Continuous (fun t : Vec e => t - s)).tendsto s
    simpa using he.eventually h'
  obtain ⟨j, hj, S, hS, h⟩ := W.near_moving_loss b
  have hnb : B.M.Near y (fun z => B.M.rep z j ≠ 0 ∧ B.M.chart j z ∈ S) :=
    ⟨j, hj, S, hS, fun _ h₁ h₂ => ⟨h₁, h₂⟩⟩
  filter_upwards [hl, hnear (B.M.near_of_isOpen P.isOpen hs), hnear hnb,
    hnear (V.openPatch _ _ (V.covers y)), hnear (V.openPatch _ _ (hm s ht)),
    hnear (V.locallyConstant _ _ _ (V.covers y) (hm s ht))] with t hl' hu' hn h₁ h₂ he
  let a : P.piece.B.X := ⟨g t, hu', hl'⟩
  have hE : V.transition h₁ h₂ = E :=
    RationalChange.eq_of_left_eq (congrArg (fun T => T.map (Int.castRingHom ℂ)) he)
  have hstep := V.transition_step h₁ h₂
  rw [hE] at hstep
  have hg := V.polarized _ _ h₂
  have hg' := V.polarized _ _ h₁
  have hd : E.act (D t) = grade W.weight W.label (W.H b a) :=
    E.act_grade _ hg.basis hg'.basis (E.piece_image_of_step hg hg' hstep)
  change E.act (D t) - _ ∈ _
  rw [hd]
  exact (h a hn.1 hn.2).1

private theorem rank_transport (E : RationalChange r) {a : Fin r → ℤ} {C : Mat r}
    (L : Submodule ℂ (Mat r)) :
    Filtered.rank (parabolicSpace a (E.l*C)) (L.map (sandwich E.l E.v)) =
      Filtered.rank (parabolicSpace a C) L := by
  have h : ∀ p, E.l.mulVec '' step a C p = step a (E.l*C) p :=
    fun p => (columnSpace_mul _ _ _).symm
  apply Filtered.rank_map_of_iff
  intro X _
  change E.act X ∈ parabolic a (E.l*C) ↔ X ∈ parabolic a C
  refine ⟨fun hx => ?_, fun hx => E.maps_parabolic h hx⟩
  simpa using E.reverse.maps_parabolic (fun p => E.reverse_image (h p)) hx

private theorem lie_transport (E : RationalChange r) (w : ℤ) (a : Fin r → ℤ) {C : Mat r}
    (hc : C.det ≠ 0) (hd : (E.l*C).det ≠ 0) :
    (lieSpace (rational_pointGroup w a C hc)).map (sandwich E.l E.v) =
      lieSpace (rational_pointGroup w a (E.l*C) hd) := by
  have h : ∀ p, E.l.mulVec '' piece a C p = piece a (E.l*C) p :=
    fun p => (columnSpace_mul _ _ _).symm
  apply le_antisymm
  · rintro _ ⟨T, hT, rfl⟩
    exact E.maps_lie (E.maps_group h) hT
  intro T hT
  exact ⟨E.reverse.act T, E.reverse.maps_lie (E.reverse.maps_group (fun p => E.reverse_image (h p))) hT,
    E.act_reverse T⟩

/-- One moving space controls the rank loss for every nearby grading
and every complex subspace containing the marked point Lie algebra. -/
theorem plot_moving_loss (V : Variation B.M r) (hg : B.M.Plot g) (hy : Locus g Y)
    (P : SmoothPiece B Y) (b : P.B.X) :
    ∃ N : Submodule ℂ (Mat r), ∀ᶠ t in 𝓝 0,
      grade V.weight V.label (V.H (g 0) (g t)) - grade V.weight V.label (V.H (g 0) (g 0)) ∈ N ∧
        Normalizes N (grade V.weight V.label (V.H (g 0) (g t))) ∧
        ∀ (ht : g t ∈ V.patch (g 0)) (L : Submodule ℂ (Mat r)), V.chartLieSpace ht ≤ L →
          Filtered.rank (parabolicSpace V.label (V.H (g 0) (g t))) (L ⊓ N) + V.data.a Y ≤
            (V.pullback P.regular).monodromyOrbitRank b +
              Filtered.rank (parabolicSpace V.label (V.H (g 0) (g t))) L := by
  let Q : Patch B Y := ⟨_, B.M.isOpen_goodCoordinates _ _, B.M.exists_goodCoordinates Y, inter_subset_left⟩
  let W := V.pullback Q.piece.regular
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.mp
    (hg.eventually_plot.and (hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0)))))
  let U := Metric.ball (0 : Vec e) δ
  have h0 : 0 ∈ U := Metric.mem_ball_self hδ
  have hc : IsPreconnected U := (convex_ball _ _).isPreconnected
  have hp : ∀ t ∈ U, B.M.Plot (fun w => g (t + w)) := fun _ h => (hu h).1
  have hm : ∀ t ∈ U, g t ∈ V.patch (g 0) := fun _ h => (hu h).2
  obtain ⟨s, hs, z, E, hstep, hdiff⟩ := arc_on_patch V Q (Metric.ball_mem_nhds 0 hδ) hc hp hm hy
  let H := lieSpace (W.rational_algebraicMonodromy z)
  let A := sandwich E.l E.v
  let N := H.comap A
  let F := fun t => V.H (g 0) (g t)
  let D := fun t => E.l * F t
  have hf (t) (ht : t ∈ U) : (F t).det ≠ 0 := (V.polarized _ _ (hm t ht)).basis
  have hd (t) (ht : t ∈ U) : (D t).det ≠ 0 := by
    unfold D
    rw [det_mul]
    exact mul_ne_zero E.det_left_ne_zero (hf t ht)
  have he (t) (p) : E.l.mulVec '' piece V.label (F t) p = piece W.label (D t) p :=
    (columnSpace_mul _ _ _).symm
  have ha (t) (ht : t ∈ U) : E.act (grade V.weight V.label (F t)) = grade W.weight W.label (D t) :=
    E.act_grade V.weight (hf t ht) (hd t ht) (he t)
  have hsub (t) (ht : t ∈ U) : grade W.weight W.label (D t) - grade W.weight W.label (W.H z z) ∈ H := by
    rw [← ha t ht]
    exact hdiff t ht
  have hct : ContinuousTorus W.weight W.label D U := by
    intro w _ i j
    have h : ContinuousOn (fun t => torusOperator V.weight V.label (F t) w) U :=
      continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun l =>
        (V.torusOperator_analyticOnNhd hp hm w k l).continuousOn
    have h' := (LinearMap.toContinuousLinearMap A).continuous.comp_continuousOn h
    refine ((continuousOn_pi.mp (continuousOn_pi.mp h' i) j).congr ?_)
    intro t ht
    exact congrArg (fun T : Mat r => T i j) (E.act_torusOperator (hf t ht) (hd t ht) (he t) w).symm
  have hss : ∀ p, step W.label (D s) p = step W.label (W.H z z) p :=
    fun p => (columnSpace_mul _ _ _).trans (hstep p)
  have hor : W.monodromyOrbitRank z = (V.pullback P.regular).monodromyOrbitRank b :=
    orbitRank_eq_of_piece V Q.piece.regular Q.piece.closure_range P z b
  have hdom : W.data.a (whole Q.piece.B.X) = V.data.a Y := by
    rw [(V.pullback_ranks Q.piece.regular B.smooth _).2, Q.piece.image_of_whole]
  refine ⟨N, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
  refine ⟨?_, ?_, ?_⟩
  · change A (grade V.weight V.label (F t) - grade V.weight V.label (F 0)) ∈ H
    rw [map_sub]
    change E.act _ - E.act _ ∈ H
    rw [ha t ht, ha 0 h0]
    simpa only [sub_sub_sub_cancel_right] using H.sub_mem (hsub t ht) (hsub 0 h0)
  · intro X hX
    let G := W.rational_genericGroup Q.piece.B.smooth z
    have hG : grade W.weight W.label (D t) ∈ lieSpace G := by
      have hb := (W.polarized z z (W.covers z)).basis
      have hz := (G.grade_mem_iff hb hb (W.torus_subset_genericGroup z)).mpr
        (pointGroup_le _ _ _ G (W.torus_subset_genericGroup z))
      simpa only [sub_add_cancel] using
        (lieSpace G).add_mem (W.lie_algebraicMonodromy_le Q.piece.B.smooth z (hsub t ht)) hz
    change A (_ - _) ∈ H
    rw [map_sub]
    change E.act (grade V.weight V.label (F t) * X) - E.act (X * grade V.weight V.label (F t)) ∈ H
    rw [E.act_mul, E.act_mul, ha t ht]
    exact W.monodromy_bracket_mem z (W.normalMonodromy_smooth Q.piece.B.smooth z) hG hX
  intro hvt L hL
  let R := rational_pointGroup W.weight W.label (D t) (hd t ht)
  have hK : (V.chartLieSpace hvt).map A = lieSpace R :=
    lie_transport E V.weight V.label (hf t ht) (hd t ht)
  have hle := moving_rank W z hc ht hs hd hss hct hsub (lieSpace R)
    (GradingLie.rational_lie R) (GradingLie.closed_lie R) (grade_mem_lie _ _ _ (hd t ht))
    (L.map A) (hK ▸ Submodule.map_mono hL)
  have hLN : (L ⊓ N).map A = L.map A ⊓ H := by
    apply le_antisymm
    · rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, hv'⟩
    rintro _ ⟨⟨v, hv, rfl⟩, hv'⟩
    exact ⟨v, ⟨hv, hv'⟩, rfl⟩
  have heq (S : Submodule ℂ (Mat r)) : Filtered.rank (parabolicSpace W.label (D t)) (S.map A) =
      Filtered.rank (parabolicSpace V.label (F t)) S := rank_transport E S
  rw [← hLN, heq, heq, hor, hdom] at hle
  exact hle

/-- The grading operators on a holomorphic plot lie in a translate of
the monodromy Lie algebra of its algebraic locus, even at a singular
center. Orbit loss at the center persists on intersecting with this
moving space. -/
theorem arc_moving_loss (V : Variation B.M r) (hg : B.M.Plot g) (hy : Locus g Y)
    (P : SmoothPiece B Y) (b : P.B.X) :
    ∃ N : Submodule ℂ (Mat r),
      (∀ᶠ t in 𝓝 0, grade V.weight V.label (V.H (g 0) (g t)) - grade V.weight V.label (V.H (g 0) (g 0)) ∈ N ∧
        Normalizes N (grade V.weight V.label (V.H (g 0) (g t)))) ∧
      Filtered.rank (parabolicSpace V.label (V.H (g 0) (g 0))) (V.pointLieSpace (g 0) ⊓ N) + V.data.a Y ≤
        (V.pullback P.regular).monodromyOrbitRank b + V.pointOrbitRank (g 0) := by
  obtain ⟨N, h⟩ := plot_moving_loss V hg hy P b
  exact ⟨N, h.mono (fun _ ht => ⟨ht.1, ht.2.1⟩), h.self_of_nhds.2.2 (V.covers (g 0)) _ le_rfl⟩

end
end ZilberPink.Coordinates.HorizontalDimension
