import ZilberPink.BKUMatchMatrix
import ZilberPink.OrbitLoss.Incidence
import ZilberPink.CodimensionTestFiber
import ZilberPink.OrbitLoss.Level
import ZilberPink.BKUAnchorSimplePoint

/-!
# A horizontal lift in the generic group

In the marking of the center, lift the flags of a plot to the
generic group through the identity. Its left logarithmic derivative
at every nearby point lowers the initial filtration by at most one.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Matrix Filter Set
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r)
    {x : B.X} {g : Vec d → B.X}

private theorem flag_lift (hg : B.M.Plot g) (hx : g 0 = x) :
    ∃ F : Vec d → Mat r, AnalyticAt ℂ F 0 ∧ F 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, g t ∈ V.patch x ∧ F t ∈ V.genericGroup x ∧
        ∀ p, step V.label (F t * V.H x x) p = step V.label (V.H x (g t)) p := by
  let G := V.rational_genericGroup B.smooth x
  let A := V.H x x
  have hu := isUnit_iff_ne_zero.mpr (V.polarized x x (V.covers x)).basis
  have hn := (V.exists_genericGroup_near B.smooth (V.openPatch x x (V.covers x))).1
  have ht : ∀ᶠ t in 𝓝 0, g t ∈ V.patch x ∧ hodgeTorus V.weight V.label (V.H x (g t)) ⊆ V.genericGroup x := by
    filter_upwards [hg.eventually_of_near (hx.symm ▸ hn)] with t h
    obtain ⟨hm, hs⟩ := h (mem_univ _)
    rw [hx] at hm hs
    exact ⟨hm, (torus_le_pointGroup _ _ _).trans hs⟩
  obtain ⟨R, hR, h₀, he⟩ := V.exists_plot_gauge (i := x) hg (by rw [hx]; exact V.covers x)
    G (ht.mono fun _ h => h.2)
  rw [hx] at he
  let F := fun t => A * (R t)⁻¹ * A⁻¹
  have ha : AnalyticAt ℂ (fun t => (R t)⁻¹) 0 :=
    CurveMatch.analytic_matrix (analytic_inverse_frame hR (by simp [h₀]))
  have hf₀ : F 0 = 1 := by simp only [F, A, h₀, inv_one, mul_one, mul_nonsing_inv _ hu]
  refine ⟨F, (analyticAt_const.fun_mul ha).fun_mul analyticAt_const, hf₀, ?_⟩
  filter_upwards [ht, he] with t h hr
  have hi := G.inv_mem hr.2.2.1
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu, ←mul_assoc] at hi
  refine ⟨h.1, hi, fun p => ?_⟩
  rw [hr.2.2.2 p]
  congr 1
  exact nonsing_inv_mul_cancel_right _ _ hu

theorem horizontal_germ (hg : B.M.Plot g) (hx : g 0 = x) :
    ∃ F : Vec d → Mat r, AnalyticAt ℂ F 0 ∧ F 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, g t ∈ V.patch x ∧ F t ∈ V.genericGroup x ∧
        (∀ p, step V.label (F t * V.H x x) p = step V.label (V.H x (g t)) p) ∧
        ∀ v, (F t)⁻¹ * fderiv ℂ F t v ∈ horizontalSpace V.label (V.H x x) := by
  obtain ⟨F, hf, hf₀, hm⟩ := flag_lift (B := B) V hg hx
  let A := V.H x x
  let L := fun t => F t * A
  have hi : g 0 ∈ V.patch x := by rw [hx]; exact V.covers x
  have ha : A.det ≠ 0 := (V.polarized x x (V.covers x)).basis
  have ht : HorizontalFrame V.label (V.H x ∘ g) L := by
    apply V.horizontalFrame_of_flags hg hi
    · intro i j
      let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
      exact (p.analyticAt _).comp (hf.fun_mul analyticAt_const)
    filter_upwards [hm] with t h
    refine ⟨?_, h.2.2⟩
    rw [show L t = F t * A from rfl, det_mul]
    exact mul_ne_zero ((V.rational_genericGroup B.smooth x).det_ne h.2.1) ha
  refine ⟨F, hf, hf₀, ?_⟩
  filter_upwards [hm, hf.eventually_analyticAt, V.eventually_horizontalFrame hg hi ht] with t h hF hL
  refine ⟨h.1, h.2.1, h.2.2, fun v i j hij => ?_⟩
  let K := fun u => L (t + u)
  have hk : K 0 = F t * A := by simp only [K, L, add_zero]
  have hd : tangent K v = fderiv ℂ F t v * A := by
    have he : HasFDerivAt F (fderiv ℂ F t) (t + 0) := by
      rw [add_zero]
      exact hF.differentiableAt.hasFDerivAt
    have hs := he.comp 0 ((hasFDerivAt_id (𝕜 := ℂ) (0 : Vec d)).const_add t)
    ext m n
    let p := ((Matrix.entryLinearMap ℂ ℂ m n).comp (LinearMap.mulRight ℂ A)).toContinuousLinearMap
    exact DFunLike.congr_fun (p.hasFDerivAt.comp 0 hs).fderiv v
  have hu := isUnit_iff_ne_zero.mpr hL.flags.self_of_nhds.1
  have hz := (mem_step_iff V.label (K 0) hu _ _).mp (hL.horizontal v j) i (by omega)
  change ((K 0)⁻¹ * tangent K v) i j = 0 at hz
  rw [hk, hd, Matrix.mul_inv_rev] at hz
  simpa only [mul_assoc] using hz

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Source codimension of special subvarieties

Goel (Hexagon 2612.05291v1, Lemma 4.5) bounds source codimension
by the loss of horizontal rank. Here the proof uses an isolated
fiber of a holomorphic incidence map. It requires neither a proper
period map nor a regular point on the period image. Compare the
period dimension argument in Baldi, Klingler and Ullmo,
*On the distribution of the Hodge locus*, §7.1.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Matrix Filter Set
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {Z : Subvariety B.X}
local notation "Y" => whole B.X

private theorem isolated_rank (hs : Z ∈ V.data.special) :
    ∃ x ∈ (Z : Set B.X), V.JointRanksAt Z x ∧
      B.M.Near x (fun y => y ∈ V.flagOrbit x x → y ∈ (Z : Set B.X)) := by
  letI := B.M.noetherian
  obtain ⟨i, y, hi, hZ⟩ := (V.special_iff_exists_maximal_transported_smooth B.smooth).mp hs
  obtain ⟨D, hD, hn, hsub⟩ := exists_component_isolation (V.closedTransported B.smooth i y hi) hZ
  obtain ⟨x, hx, hxD, hj⟩ := V.exists_joint_ranks B.smooth hD hn
  refine ⟨x, hx, hj, (B.M.near_of_isOpen hD.isOpen_compl hxD).mono fun t ht h => ?_⟩
  exact (hsub (V.flagOrbit_subset_transported (V.covers x) (hZ.1 hx) h)).resolve_right ht

/-- At a point attaining the ranks of `Z`, the loss of adjoint
horizontal rank bounds the codimension of `Z` in the base. -/
theorem codimension_of_special (hs : Z ∈ V.data.special) :
    ∃ x ∈ (Z : Set B.X), V.JointRanksAt Z x ∧
      sdim Y - sdim Z ≤
        horizontalRank V.label (V.H x x) (lieSpace (V.rational_genericGroup B.smooth x)) -
          horizontalRank V.label (V.H x x) (V.pointLieSpace x) := by
  obtain ⟨x, hx, hj, hiso⟩ := isolated_rank V hs
  obtain ⟨A⟩ := B.smooth.2.immersedPlot x
  obtain ⟨D⟩ := hj.2.2.1
  let u := D.q ∘ B.M.chart D.j ∘ A.g
  have ha : AnalyticAt ℂ u 0 := D.analytic.comp_of_eq
    (A.plot.analytic_chart (by rw [A.center]; exact D.recovers.self hx |>.1))
    (congrArg (B.M.chart D.j) A.center)
  have h₀ : u 0 = 0 := by simp only [u, Function.comp_apply, A.center, D.origin]
  obtain ⟨F, hF, hF₀, hg⟩ := horizontal_germ V A.plot A.center
  let g := V.rational_genericGroup B.smooth x
  let h := V.markedGroup_rational (V.covers x)
  have hl := pointGroup_le _ _ _ g (V.torus_subset_genericGroup x)
  refine ⟨x, hx, hj, codimension_of_isolated g h hl (V.polarized _ _ (V.covers x)).basis
    V.label hF hF₀ ha (hg.mono fun _ ht => ⟨ht.2.1, ht.2.2.2⟩) ?_⟩
  have transfer {P : B.X → Prop} (hP : B.M.Near x P) :
      ∀ᶠ t in 𝓝 0, P (A.g t) :=
    A.plot.eventually_of_near (by rw [A.center]; exact hP)
  filter_upwards [hg, A.eventually_parameters, transfer D.recovers, transfer hiso] with t ht he hu hi hut horb
  obtain ⟨T, hT, heq⟩ := horb
  have hZ : A.g t ∈ (Z : Set B.X) := hi ⟨ht.1, T, hT, fun p =>
    (columnSpace_mul _ _ _).symm.trans ((heq p).symm.trans (ht.2.2.1 p))⟩
  have ht' : D.g (u t) = A.g t := (hu hZ).2
  rw [hut, h₀, D.center] at ht'
  rw [←ht', A.origin] at he
  exact he.symm

/-- If the orbit codimension does not exceed the codimension in the
base, every generic infinitesimal direction is horizontal modulo
the specialized Lie algebra at a point attaining the ranks of Z. -/
theorem horizontal_of_special (hs : Z ∈ V.data.special)
    (hd : V.data.a Y - V.data.a Z ≤ sdim Y - sdim Z) :
    ∃ x ∈ (Z : Set B.X), V.pointOrbitRank x = V.data.a Z ∧
      lieSpace (V.rational_genericGroup B.smooth x) ≤
        V.pointLieSpace x ⊔ horizontalSpace V.label (V.H x x) := by
  obtain ⟨x, hx, hj, hb⟩ := codimension_of_special V hs
  refine ⟨x, hx, hj.2.1, ?_⟩
  let g := V.rational_genericGroup B.smooth x
  let H := V.pointLieSpace x
  let W := H ⊔ horizontalSpace V.label (V.H x x)
  have hl : H ≤ lieSpace g := lieSpace_mono (V.markedGroup_rational (V.covers x)) g
    (pointGroup_le _ _ _ g (V.torus_subset_genericGroup x))
  rw [horizontalRank_sub hl V.label (V.polarized _ _ (V.covers x)).basis] at hb
  change sdim Y - sdim Z ≤ Filtered.rank (parabolicSpace V.label (V.H x x)) (lieSpace g) -
    V.pointOrbitRank x - Filtered.rank W (lieSpace g) at hb
  rw [← V.domain_eq_generic_rank x, hj.2.1, Filtered.rank] at hb
  have he : lieSpace g ⊓ W = lieSpace g :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact inf_eq_left.mp he

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Strict source inequalities under a monodromy level hypothesis

The trace complement need not be a subspace of connected monodromy.
Its generated ideal, however, must meet monodromy nontrivially at
any strict drop. The stationary part need not satisfy a level bound.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Matrix Set GradeProjection
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth x)
local notation "M" => lieSpace (V.rational_algebraicMonodromy x)
local notation "H" => V.pointLieSpace x
local notation "Y" => whole B.X

private theorem orthogonal_moving {I : Submodule ℂ (Mat r)} (hle : I ≤ G)
    (hi : ∀ A ∈ G, ∀ T ∈ I, A*T-T*A ∈ I) (hd : I ⊓ M = ⊥) {T : Mat r} (ht : T ∈ I) :
    ∀ A ∈ M, (T*A).trace = 0 := by
  obtain ⟨hl, hm, hp⟩ := V.monodromy_ideal B.smooth x
  have mg : M ≤ G := hl.trans (V.rational_genericGroup B.smooth x).derivedSpan_le
  have comm (A : Mat r) (ha : A ∈ M) : T*A = A*T := by
    apply sub_eq_zero.mp
    have hz : T*A-A*T ∈ I ⊓ M := by
      refine ⟨?_, hm _ (hle ht) _ ha⟩
      rw [←neg_sub]
      exact I.neg_mem (hi _ (mg ha) _ ht)
    exact hd.le hz
  intro A ha
  rw [←hp] at ha
  induction ha using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨U, hu, S, _, rfl⟩ := ha
    rw [mul_sub, trace_sub, ←mul_assoc, comm U hu, mul_assoc, trace_mul_comm U, mul_assoc, sub_self]
  | zero => rw [mul_zero, trace_zero]
  | add A D _ _ ha hb => rw [mul_add, trace_add, ha, hb, add_zero]
  | smul t A _ ha => rw [mul_smul_comm, trace_smul, ha, smul_zero]

private theorem meets_moving {I C : Submodule ℂ (Mat r)} (hc : C ≤ I)
    (hle : I ≤ G) (hi : ∀ A ∈ G, ∀ T ∈ I, A*T-T*A ∈ I)
    (h : TraceComplement G H C) (hd : V.pointOrbitRank x < V.data.a Y) : I ⊓ M ≠ ⊥ := by
  intro he
  apply hd.ne ((V.pointOrbitRank_eq_iff_monodromy_le (B := B) x).mpr ?_)
  intro A ha
  obtain ⟨U, hu, T, ht, heq⟩ := Submodule.mem_sup.mp
    (h.sup_eq.ge (V.lie_algebraicMonodromy_le B.smooth x ha))
  have hz : T = 0 := by
    refine h.nondegenerate T ht fun S hS => ?_
    have ha' := orthogonal_moving V x hle hi he (hc hS) A ha
    rwa [←heq, mul_add, trace_add, h.orthogonal S hS U hu, zero_add, trace_mul_comm] at ha'
  rw [←heq, hz, add_zero]
  exact hu

/-- At a strict drop with no nonhorizontal deficit there is a
nonzero rational ideal of the generic algebra inside monodromy
in adjoint filtration step F⁻². -/
theorem small_moving_ideal
    (hd : V.pointOrbitRank x < V.data.a Y)
    (hg : G ≤ H ⊔ horizontalSpace V.label (V.H x x)) :
    ∃ J : Submodule ℂ (Mat r), J ≠ ⊥ ∧ RationalSpace J ∧ J ≤ M ∧
      (∀ A ∈ G, ∀ T ∈ J, A*T-T*A ∈ J) ∧ J ≤ filtrationSpace V.label (V.H x x) 2 ∧
      (V.data.a Y - V.pointOrbitRank x = 1 → J ≤ horizontalSpace V.label (V.H x x)) := by
  obtain ⟨C, h⟩ := trace_complement (B := B) V x
  obtain ⟨I, hr, hl, hi, hc, hmin⟩ := bracket_ideal (GradingLie.closed_lie _) h.rational h.sup_eq h.stable
  have hb : C ≤ horizontalSpace V.label (V.H x x) := by
    have ha := V.grade_mem_markedLie (V.covers x)
    exact horizontal_of_disjoint (V.polarized _ _ (V.covers x)).basis h.disjoint
      (GradingLie.closed_lie (V.markedGroup_rational (V.covers x)) _ ha) (h.stable _ ha)
      (hc.trans (hl.trans hg))
  have ht := filtration_two_of_generated (V.polarized _ _ (V.covers x)).basis hb hmin
  exact ⟨I ⊓ M, meets_moving V x hc hl hi h hd,
    fun σ A hA => ⟨hr σ A hA.1, (V.rational_algebraicMonodromy x).map_mem_lie σ hA.2⟩, inf_le_right,
    fun A hA T hT => ⟨hi A hA T hT.1, (V.monodromy_ideal B.smooth x).2.1 A hA T hT.2⟩,
    inf_le_left.trans ht, fun he =>
      inf_le_left.trans (filtration_one_of_generated V x h he hb hmin)⟩

variable {x} {z : B.X} {Z : Subvariety B.X}

/-- Test the level on connected monodromy at just one point. Every
proper special has orbit codimension strictly greater than its
codimension in the source. The fixed part is unrestricted. -/
theorem strict_of_level (hn : MonodromyLevelAboveTwo (B := B) V z)
    (hs : Z ∈ V.data.special) (hz : Z < Y) : V.data.e Z < V.data.e Y := by
  by_contra! he
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim] at he
  obtain ⟨y, _, hr, hg⟩ := horizontal_of_special V hs (by omega)
  have hd := hr.trans_lt (V.domain_lt_of_special_smooth B.smooth hs hz)
  obtain ⟨J, hJ, hrat, hle, hi, hf, _⟩ := small_moving_ideal V y hd hg
  exact hJ (hn.at_point y J hrat hle hi hf)

/-- For an orbit loss of one, an enlargement to a special
subvariety with the same rank already forces the horizontal
constraint, since the enlargement is still proper. -/
theorem horizontal_at_unit_loss (hd : V.data.a Y - V.data.a Z = 1) :
    ∃ T : Subvariety B.X, Z ≤ T ∧ V.data.a T = V.data.a Z ∧
      ∃ y ∈ (T : Set B.X), V.pointOrbitRank y = V.data.a T ∧
        lieSpace (V.rational_genericGroup B.smooth y) ≤
          V.pointLieSpace y ⊔ horizontalSpace V.label (V.H y y) := by
  obtain ⟨T, hs, hT, he⟩ := V.exists_special_above B.smooth.1 Z
  have hr := (V.domain_eq_smooth B.smooth hT he.symm).symm
  have hlt : T < Y := lt_of_le_of_ne (le_whole _) (fun h => by rw [h] at hr; omega)
  have hm := sdim_strictMono B.smooth.1 hlt
  exact ⟨T, hT, hr, horizontal_of_special V hs (by omega)⟩

/-- Simplicity and full monodromy are sufficient to read the
ideal criterion from the levels of the generic algebra. -/
theorem monodromyAbove_of_simple {k : ℤ} (hf : V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)))
    (hn : ¬LevelAtMost (B := B) V k) : MonodromyLevelAbove (B := B) V z k := by
  intro J hr hl hi ht
  rcases hs J hr hl (fun A ha => hi A ((hf.at_point z).le ha)) with h|h
  · exact h
  rw [h, hf.at_point z] at ht
  exact (hn ((level_iff_filtration V z k).mpr ht)).elim

/-- If every rationally simple monodromy ideal has level at
least two, no closed irreducible input can lose exactly one
orbit dimension. This includes points and allows fixed parts. -/
theorem ne_one_of_level (hn : MonodromyLevelAbove (B := B) V z 1) (Z : Subvariety B.X) :
    V.data.a Y - V.data.a Z ≠ 1 := by
  intro hd
  obtain ⟨T, _, he, y, _, hr, hg⟩ := horizontal_at_unit_loss V hd
  have ht : V.data.a Y - V.pointOrbitRank y = 1 := by rw [hr, he, hd]
  obtain ⟨J, hJ, hrat, hle, hi, _, hf⟩ := small_moving_ideal V y (by omega) hg
  exact hJ (hn.at_point y J hrat hle hi (hf ht))

/-- Every simple full factor with a unit loss has only the
adjoint types of absolute degree at most one. -/
theorem level_of_unit_loss (hf : V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)))
    (hd : V.data.a Y - V.pointOrbitRank x = 1) : LevelAtMostOne (B := B) V := by
  by_contra hn
  apply ne_one_of_level V (monodromyAbove_of_simple V hf hs hn) (point x)
  rwa [Variation.domain_point]

theorem level_of_horizontal_drop (hf : V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)))
    (hd : V.pointOrbitRank x < V.data.a Y)
    (hg : lieSpace (V.rational_genericGroup B.smooth x) ≤
      V.pointLieSpace x ⊔ horizontalSpace V.label (V.H x x)) : LevelAtMostTwo (B := B) V := by
  by_contra hn
  obtain ⟨J, hJ, hr, hl, hi, ht, _⟩ := small_moving_ideal V x hd hg
  exact hJ ((monodromyAbove_of_simple V hf hs hn).at_point x J hr hl hi ht)

end
end ZilberPink.Coordinates.OrbitLoss
