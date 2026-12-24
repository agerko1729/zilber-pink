import ZilberPink.PeriodBounds.FlagLine
import ZilberPink.PeriodBounds.Graphs

/-!
# Differential equations for the line representing a flag

A marking of the span is only defined up to a scalar. The image of
one distinguished column is the line of the actual Hodge flag.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B C : ModelObj} {r m s d : ℕ} {V : Variation B.M r}
  {ρ : Mat r → Mat s} {I : B.X → Vec m →ₗ[ℂ] Vec s} {S : B.X → Vec s →ₗ[ℂ] Vec m}
  {F : B.X → B.X → Mat m}

theorem ProjectedLocal.pullback (h : ProjectedLocal V ρ I S F) {f : C.X → B.X}
    (hf : C.M.RegularInCharts B.M f) :
    ProjectedLocal (V.pullback hf) ρ (I ∘ f) (S ∘ f) (fun x y => F (f x) (f y)) :=
  fun x => hf.preimage_near (h (f x))

theorem reframe_left (I : Vec m →ₗ[ℂ] Vec s) (S : Vec s →ₗ[ℂ] Vec m)
    (h : S.comp I = LinearMap.id) {M : Mat m} (hu : M.det ≠ 0) :
    ((M⁻¹).mulVecLin.comp S).comp (I.comp M.mulVecLin) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change (M⁻¹).mulVec (S (I (M.mulVec v))) = v
  rw [show S (I (M.mulVec v)) = _ from DFunLike.congr_fun h _,
    LinearMap.id_apply, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu), one_mulVec]

theorem reframe_range (I : Vec m →ₗ[ℂ] Vec s) {M : Mat m} (hu : M.det ≠ 0) :
    (I.comp M.mulVecLin).range = I.range := by
  have h : Function.Surjective M.mulVecLin :=
    mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu))
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr h, Submodule.map_top]

theorem reframe_change (I : Vec m →ₗ[ℂ] Vec s) (S : Vec s →ₗ[ℂ] Vec m) (T : Mat s) (A M : Mat m) :
    LinearMap.toMatrix' ((A.mulVecLin.comp S).comp (T.mulVecLin.comp (I.comp M.mulVecLin))) =
      A * LinearMap.toMatrix' (S.comp (T.mulVecLin.comp I)) * M := by
  have h (B : Mat m) : LinearMap.toMatrix' B.mulVecLin = B := LinearMap.toMatrix'_toLin' B
  simp only [LinearMap.toMatrix'_comp, h, Matrix.mul_assoc]

theorem ProjectedLocal.gauge (h : ProjectedLocal V ρ I S F) {M : B.X → Mat m}
    (hu : ∀ x, (M x).det ≠ 0) :
    ProjectedLocal V ρ (fun x => (I x).comp (M x).mulVecLin)
      (fun x => ((M x)⁻¹).mulVecLin.comp (S x)) (fun x y => (M x)⁻¹ * F x y * M y) := by
  intro x
  refine (h x).mono fun y he hy => ?_
  obtain ⟨hr, a, hn, ha⟩ := he hy
  dsimp only
  rw [reframe_range _ (hu y), reframe_range _ (hu x), reframe_change, ha,
    mul_smul_comm, smul_mul_assoc]
  exact ⟨hr, a, hn, rfl⟩

structure FlagEquation (B : ModelObj) (V : Variation B.M r) where
  m : ℕ
  n : ℕ
  col : Fin m
  I : B.X → Vec m →ₗ[ℂ] Vec (FlagLine.size V.label)
  R : B.X → Vec (FlagLine.size V.label) →ₗ[ℂ] Vec m
  left : ∀ x, (R x).comp (I x) = LinearMap.id
  F : B.X → B.X → Mat m
  u : Fin n → B.X → ℂ
  A : B.X → Fin n → Mat m
  system : Pfaffian B F u A
  transition : ProjectedLocal V (FlagLine.rep V.label) I R F
  flag : ∀ x, ∃ a : ℂ, a ≠ 0 ∧ FlagLine.generator V.label (V.H x x) = a • I x (Pi.single col 1)

namespace FlagEquation
variable (P : FlagEquation B V)

def pullback {f : C.X → B.X} (hf : C.M.RegularInCharts B.M f) : FlagEquation C (V.pullback hf) :=
  ⟨P.m, P.n, P.col, P.I ∘ f, P.R ∘ f, fun _ => P.left _, fun x y => P.F (f x) (f y),
    fun i => P.u i ∘ f, P.A ∘ f, P.system.pullback hf, P.transition.pullback hf, fun _ => P.flag _⟩

private theorem recover (x : B.X) {w : Vec (FlagLine.size V.label)} (hw : w ∈ (P.I x).range) :
    P.I x (P.R x w) = w := by
  obtain ⟨v, rfl⟩ := hw
  exact congrArg (P.I x) (DFunLike.congr_fun (P.left x) v)

/-- Coordinates for a proposed flag, using the frame at the center.
The algebraic locus inherits recovery in this fixed embedding. -/
def coords (x : B.X) (S : B.X → Mat r) : B.X → Vec P.m := P.R x ∘ FlagLine.generator V.label ∘ S

theorem regular (x : B.X) {S : B.X → Mat r} (hS : RegularMatrix B S) :
    ScalarVec B (P.coords x S) := (FlagLine.regular V.label hS).map (P.R x)

theorem incidence {g : Vec d → B.X} {S : B.X → Mat r} (hu : ∀ y, (S y).det ≠ 0)
    (hg : B.M.Plot g) (hl : FlagLift V S g) :
    ∀ᶠ t in 𝓝 0, P.I (g 0) (P.coords (g 0) S (g t)) = FlagLine.generator V.label (S (g t)) ∧
      ∃ a : ℂ, P.coords (g 0) S (g t) = a • (P.F (g 0) (g t)).mulVec (Pi.single P.col 1) := by
  let x := g 0
  filter_upwards [hl, hg.eventually_of_near (V.openPatch _ _ (V.covers x)),
    hg.eventually_of_near (P.transition x)] with t ht hx hP
  let y := g t
  let e := V.transition hx (V.covers y)
  let U := e.l * V.H y y
  have hd : U.det ≠ 0 := by
    rw [show U = e.l * V.H y y from rfl, det_mul]
    exact mul_ne_zero e.det_left_ne_zero (V.polarized _ _ (V.covers y)).basis
  have he (p) : step V.label U p = step V.label (S y) p :=
    (columnSpace_mul ..).trans ((V.transition_step hx (V.covers y) p).trans (ht p).symm)
  obtain ⟨c, _, hc⟩ := FlagLine.proportional V.label hd (hu y) he
  obtain ⟨a, _, ha⟩ := P.flag y
  obtain ⟨hR, b, hb, hF⟩ := hP hx
  let z : Vec P.m := Pi.single P.col 1
  let T := FlagLine.rep V.label e.l
  have hz : FlagLine.generator V.label (S y) = (c*a) • T.mulVec (P.I y z) := by
    rw [hc, show U = e.l * V.H y y from rfl, FlagLine.generator_mul, ha, mulVec_smul, smul_smul]
  have hmem : FlagLine.generator V.label (S y) ∈ (P.I x).range := by
    rw [← hR, hz]
    exact Submodule.smul_mem _ _ ⟨_, LinearMap.mem_range_self _ _, rfl⟩
  refine ⟨P.recover x hmem, c*a/b, ?_⟩
  change P.R x (FlagLine.generator V.label (S y)) = _ • (P.F x y).mulVec z
  rw [hz, map_smul, hF, smul_mulVec, LinearMap.toMatrix'_mulVec, smul_smul, div_mul_cancel₀ _ hb]
  rfl

theorem coords_ne {g : Vec d → B.X} {S : B.X → Mat r} (hS : RegularMatrix B S)
    (hu : ∀ y, (S y).det ≠ 0) (hg : B.M.Plot g) (hl : FlagLift V S g)
    {Y : Subvariety B.X} (hd : Locus g Y) {y : B.X} (hy : y ∈ (Y : Set B.X)) :
    P.coords (g 0) S y ≠ 0 := by
  have hc := ((P.regular (g 0) hS).map (P.I (g 0))).closed_eq (FlagLine.regular V.label hS)
  have hh := hd.minimal _ hc ((P.incidence hu hg hl).mono fun _ ht => ht.1) hy
  intro h
  apply FlagLine.ne_zero V.label (hu y)
  change P.I (g 0) (P.coords (g 0) S y) = _ at hh
  rw [h, map_zero] at hh
  exact hh.symm
end FlagEquation

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Vertical tangents preserve the period line

The regular coordinates of the line and the Pfaffian form both have
zero derivative in directions killed by the base projection.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
open private μ from ZilberPink.PeriodBounds.Differential
noncomputable section

variable {B C : ModelObj} {r d n m : ℕ}

private theorem line_tangent {G : Vec d → Mat m} {H : Vec d → Vec m} {e : Vec m} {w : Vec d}
    (hg : AnalyticAt ℂ G 0) (hh : AnalyticAt ℂ H 0) (hz : fderiv ℂ H 0 w = 0)
    (h : ∀ t, ∃ a : ℂ, (G t).mulVec (H t) = a • e) :
    ∃ a : ℂ, (fderiv ℂ G 0 w).mulVec (H 0) = a • e := by
  let L := Submodule.span ℂ {e}
  obtain ⟨N, hN⟩ := L.exists_isCompl
  let Q := (N.projection L hN.symm).toContinuousLinearMap
  have hQ (x : Vec m) : Q x = 0 ↔ x ∈ L := Submodule.projection_apply_eq_zero_iff hN.symm
  let P : Mat m →L[ℂ] Vec m →L[ℂ] Vec m := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (mulVecBilin ℂ ℂ))
  have hP := P.hasFDerivAt_of_bilinear hg.differentiableAt.hasFDerivAt hh.differentiableAt.hasFDerivAt
  have he : (fun t => Q (P (G t) (H t))) =ᶠ[𝓝 0] fun _ => 0 := Eventually.of_forall fun t => by
    obtain ⟨a, ha⟩ := h t
    exact (hQ _).mpr (Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩)
  have hf := (Q.hasFDerivAt.comp 0 hP).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)
  have ht := (hQ _).mp (DFunLike.congr_fun hf w)
  change (G 0).mulVec (fderiv ℂ H 0 w) + (fderiv ℂ G 0 w).mulVec (H 0) ∈ L at ht
  rw [hz, mulVec_zero, zero_add] at ht
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ht
  exact ⟨a, ha.symm⟩

variable {V : Variation B.M r} {F : B.X → B.X → Mat m} {u : Fin n → B.X → ℂ}
  {A : B.X → Fin n → Mat m} {I : B.X → Vec m →ₗ[ℂ] Vec (FlagLine.size V.label)}
  {j : Fin m} {s : B.X → Vec m} {f : C.X → B.X} {M : C.X → Mat m}

theorem Pfaffian.projected_vertical (h : Pfaffian B F u A)
    (hI : ∀ x, ∃ a : ℂ, a ≠ 0 ∧ FlagLine.generator V.label (V.H x x) = a • I x (Pi.single j 1))
    (hf : C.M.RegularInCharts B.M f) (hs : ∀ i, Scalar B (fun x => s x i)) (hn : ∀ y, s (f y) ≠ 0)
    (hM : RegularMatrix C M) (hU : ∀ y, (M y).det ≠ 0)
    (hline : ∀ y, ∃ a : ℂ, (M y).mulVec (s (f y)) = a • (Pi.single j 1 : Vec m)) :
    ProjectedVertical (V.pullback hf) (FlagLine.rep V.label)
      (fun x => (I (f x)).comp (M x).mulVecLin) (fun x y => (M x)⁻¹ * F (f x) (f y) * M y) f := by
  intro d q hq l hl w hw X he
  let z := q 0
  let x := f z
  let G := M ∘ q
  let H := s ∘ f ∘ q
  let U := F x ∘ f ∘ q
  let D := fderiv ℂ (fun t => (G 0)⁻¹ * U t * G t) 0 w
  let L := fderiv ℂ (FlagLine.rep V.label) 1 X
  have hp := hf.preservesPlots hq
  obtain ⟨ha, he'⟩ := h.equation _ hp
  have hz : fderiv ℂ U 0 w = 0 := by
    have ht (i) := (h.coord i).vertical hp hl hw
    simpa only [ht, zero_smul, Finset.sum_const_zero, mul_zero] using he'.self_of_nhds w
  have hH : AnalyticAt ℂ H 0 := analyticAt_pi_iff.mpr fun i => (hs i).analytic hp
  have hHz : fderiv ℂ H 0 w = 0 := by
    ext i
    let p := (LinearMap.proj i : Vec m →ₗ[ℂ] ℂ).toContinuousLinearMap
    have h' := (p.hasFDerivAt.comp 0 hH.differentiableAt.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun h' w).symm.trans ((hs i).vertical hp hl hw)
  have hG : AnalyticAt ℂ G 0 := hM.analytic hq
  have hunit : IsUnit (G 0).det := isUnit_iff_ne_zero.mpr (hU z)
  have hD : G 0 * D = fderiv ℂ G 0 w := by
    have hUG := μ.hasFDerivAt_of_bilinear ha.differentiableAt.hasFDerivAt hG.differentiableAt.hasFDerivAt
    have hk : fderiv ℂ (fun t => (G 0)⁻¹ * (U t * G t)) 0 w =
        (G 0)⁻¹ * (U 0 * fderiv ℂ G 0 w + fderiv ℂ U 0 w * G 0) :=
      DFunLike.congr_fun ((μ (G 0)⁻¹).hasFDerivAt.comp 0 hUG).fderiv w
    simp only [D, mul_assoc, hk, show U 0 = 1 from h.origin x, hz, one_mul, zero_mul, add_zero,
      mul_nonsing_inv_cancel_left _ _ hunit]
  let e := (Pi.single j 1 : Vec m)
  obtain ⟨a, ha⟩ := hline z
  change (G 0).mulVec (H 0) = a • e at ha
  have han : a ≠ 0 := by
    intro hh
    apply hn z
    apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hunit)
    simpa only [hh, zero_smul, mulVec_zero] using ha
  obtain ⟨b, hb⟩ := line_tangent (e := e) hG hH hHz fun t => hline (q t)
  have hX := LinearMap.congr_fun he (H 0)
  change L.mulVec (I x ((G 0).mulVec (H 0))) = I x ((G 0).mulVec (D.mulVec (H 0))) at hX
  rw [mulVec_mulVec, hD, ha, hb, map_smul, map_smul, mulVec_smul] at hX
  have hL : L.mulVec (I x e) = (a⁻¹ * b) • I x e := by
    rw [← smul_smul, ← hX, inv_smul_smul₀ han]
  obtain ⟨c, _, hc⟩ := hI x
  apply (FlagLine.stabilizer V.label (V.polarized x x (V.covers x)).basis X).mp
  refine ⟨a⁻¹ * b, ?_⟩
  change L.mulVec (FlagLine.generator V.label (V.H x x)) = _
  rw [hc, mulVec_smul, hL, smul_comm]

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Retaining the orbit dimension on projection

Lift the plot by the inverse solution of the period-line system.
The regular incidence equations on the closure imply the vertical
condition needed to project the Lie-algebra bound.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.FlagEquation
open Matrix Filter Set SolutionGraph
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r e : ℕ} {V : Variation B.M r}
  (P : FlagEquation B V) {S : B.X → Mat r} {g : Vec e → B.X} {Y : Subvariety B.X}

def rel (x y : (space B P.m).X) : Mat P.m :=
  (SolutionGraph.matrix x)⁻¹ * P.F (project x) (project y) * SolutionGraph.matrix y

private theorem lifted (hu : ∀ y, (S y).det ≠ 0) (hg : B.M.Plot g) (hi : Immersive g)
    (hl : FlagLift V S g) :
    ∃ k : Vec e → (space B P.m).X, (space B P.m).M.Plot k ∧ Immersive (B := space B P.m) k ∧
      project ∘ k = g ∧ (∀ᶠ t in 𝓝 0, P.rel (k 0) (k t) = 1) ∧
      ∀ᶠ t in 𝓝 0, ∃ a : ℂ,
        (SolutionGraph.matrix (k t)).mulVec (P.coords (g 0) S (project (k t))) = a • (Pi.single P.col 1 : Vec P.m) := by
  let F := P.F (g 0) ∘ g
  have hF : AnalyticAt ℂ F 0 := (P.system.equation g hg).1
  have h0 : F 0 = 1 := P.system.origin _
  have hd : (F 0).det ≠ 0 := by simp [h0]
  have ha : AnalyticAt ℂ (fun t => (F t)⁻¹) 0 := (analytic_inv_frame_at hd).comp hF
  obtain ⟨k, hk, hi', he, hm⟩ := exists_graph hg hi ha (by simp [h0])
  have hn : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 :=
    hF.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hd)
  have hm₀ : SolutionGraph.matrix (k 0) = 1 := by simpa [h0] using hm.self_of_nhds
  have he' (t) : project (k t) = g t := congrFun he t
  refine ⟨k, hk, hi', he, ?_, ?_⟩
  · filter_upwards [hm, hn] with t ht hn'
    rw [rel, hm₀, inv_one, one_mul, ht, he', he']
    exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn')
  filter_upwards [hm, hn, P.incidence hu hg hl] with t ht hn' hp
  obtain ⟨a, ha⟩ := hp.2
  refine ⟨a, ?_⟩
  rw [ht, he', ha, mulVec_smul, mulVec_mulVec, show P.F (g 0) (g t) = F t from rfl,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn'), one_mulVec]

theorem bound (P : FlagEquation B V) (hS : RegularMatrix B S) (hu : ∀ y, (S y).det ≠ 0)
    (hg : B.M.Plot g) (hi : Immersive g) (hd : Locus g Y) (hl : FlagLift V S g)
    (Q : SmoothPiece B Y) (x : Q.B.X) :
    (e : ℤ) + (V.pullback Q.regular).monodromyOrbitRank x ≤ sdim Y := by
  obtain ⟨k, hk, hki, he, hh, hinc⟩ := P.lifted hu hg hi hl
  obtain ⟨Z, hz⟩ := exists_locus (B := space B P.m) hk
  let hf := SolutionGraph.regular B P.m
  have hy : hf.imageClosure Z = Y := (he ▸ hz.image hf).unique hd
  let s := P.coords (g 0) S
  have hs : ScalarVec B s := P.regular _ hS
  have hmem := hz.minimal _ (((hs.comp hf).action (regular_matrix B P.m)).closed_column P.col) hinc
  obtain ⟨u, A, hU⟩ := (P.system.pullback hf).gauge (regular_matrix B P.m) SolutionGraph.unit
  change Pfaffian _ P.rel u A at hU
  obtain ⟨R, D, hD, hIm⟩ := hU.patch_images Z
  let p := R.piece
  let π := project ∘ p.val
  let hπ := hf.comp p.regular
  let M := SolutionGraph.matrix ∘ p.val
  have hc := (closure_projected_range hf p).trans (congrArg (fun w : Subvariety B.X => (w : Set B.X)) hy)
  have hY (y) : π y ∈ (Y : Set B.X) := hc.subset (subset_closure (mem_range_self y))
  have hM : RegularMatrix p.B M := (regular_matrix B P.m).comp p.regular
  have hMu (y) : (M y).det ≠ 0 := SolutionGraph.unit (p.val y)
  have hline (y) : ∃ a : ℂ, (M y).mulVec (s (π y)) = a • (Pi.single P.col 1 : Vec P.m) :=
    hmem (p.range_val.subset (mem_range_self y)).2
  have hv : ProjectedVertical (V.pullback hπ) (FlagLine.rep V.label)
      (fun x => (P.I (π x)).comp (M x).mulVecLin) (fun x y => P.rel (p.val x) (p.val y)) π := by
    exact P.system.projected_vertical P.flag hπ hs
      (fun y => P.coords_ne hS hu hg hl hd (hY y)) hM hMu hline
  have hloc := (P.transition.pullback hπ).gauge hMu
  have hleft (y) := reframe_left _ _ (P.left (π y)) (hMu y)
  obtain ⟨t, b, ⟨hit, ht⟩, hb, hbi, hbd, hbe⟩ := R.lift_plot hk hki hz
    ((hi.recenter hg).and (hU.recenter hk hh))
  have hp : Immersive (B := B) (π ∘ b) := by
    apply hit.congr
    exact hbe.mono fun z h => (congrFun he _).symm.trans (congrArg project h.symm)
  have hbh : ∀ᶠ z in 𝓝 0, P.rel (p.val (b 0)) (p.val (b z)) = 1 := by
    have hb₀ : p.val (b 0) = k t := by simpa only [Function.comp_apply, add_zero] using hbe.eq_of_nhds
    filter_upwards [hbe, ht] with z he hh
    rw [hb₀, show p.val (b z) = k (t + z) from he, hh]
  rw [← orbitRank_eq_of_piece V hπ hc Q (b 0) x]
  exact image_projected_dimension hIm (hU.pullback p.regular) (FlagLine.regularHom V.label univ)
    hleft hloc hD.closed_rank_le hD.closed_le hπ hY hb hbi hp hbd hbh hv (b 0)

end
end ZilberPink.Coordinates.HorizontalDimension.FlagEquation
