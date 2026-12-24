import ZilberPink.FlagSlice
import ZilberPink.PeriodBounds.Loci
import ZilberPink.PointSliceAffine

/-!
# Matrix graphs in the product with the general linear group

The group is the principal open on which the determinant is nonzero.
It will carry either a normalized flag chart or an inverse solution.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.SolutionGraph

open Matrix Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

def determinant (r : ℕ) : PrimeChart.Pol (r*r) :=
  (unpack (MvPolynomial.X : Fin (r*r) → PrimeChart.Pol (r*r))).det

theorem eval_det {r : ℕ} (v : Vec (r*r)) :
    MvPolynomial.eval v (determinant r) = (unpack v).det := by
  rw [determinant, (MvPolynomial.eval v).map_det]
  congr 1
  ext i j
  exact MvPolynomial.eval_X _

theorem det_ne (r : ℕ) : determinant r ≠ 0 := by
  intro h
  have he := eval_det (pack (1 : Mat r))
  simp [h] at he

abbrev fiber (r : ℕ) := AffinePrincipal.obj (determinant r) (det_ne r)
abbrev space (B : ModelObj) (r : ℕ) := B.product (fiber r)

variable {B : ModelObj} {r e n : ℕ}

def project (x : (space B r).X) : B.X := x.fst

def matrix (x : (space B r).X) : Mat r := unpack (AffinePrincipal.back (determinant r) x.snd).val

theorem regular (B : ModelObj) (r : ℕ) : (space B r).M.RegularInCharts B.M project :=
  B.M.regular_fst (fiber r).M

theorem regular_matrix (B : ModelObj) (r : ℕ) : RegularMatrix (space B r) matrix :=
  fun i j => (AffinePrincipal.sliceCoord_regular _ (det_ne r) (Segre.index i j)).comp
    (B.M.regular_snd (fiber r).M)

theorem unit (x : (space B r).X) : (matrix x).det ≠ 0 := by
  rw [matrix, ← eval_det]
  exact (AffinePrincipal.back (determinant r) x.snd).property

private def into (D : Mat r) (hd : D.det ≠ 0) : (fiber r).X :=
  AffinePrincipal.into _ ⟨pack D, by simpa [AffinePrincipal.region, eval_det] using hd⟩

variable {g : Vec e → B.X}

/-- Lift an arbitrary plot together with an analytic invertible matrix germ. -/
theorem graph_of_plot (hg : B.M.Plot g) {F : Vec e → Mat r}
    (hF : AnalyticAt ℂ F 0) (hd : (F 0).det ≠ 0) :
    ∃ k : Vec e → (space B r).X, (space B r).M.Plot k ∧ project ∘ k = g ∧
      ∀ᶠ t in 𝓝 0, matrix (k t) = F t := by
  have hu : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 :=
    hF.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hd)
  let L t := if ht : (F t).det ≠ 0 then into (F t) ht else into 1 (by simp)
  let k : Vec e → (space B r).X := fun t => ⟨g t,L t⟩
  have hm : ∀ᶠ t in 𝓝 0, matrix (k t) = F t := by
    filter_upwards [hu] with t ht
    simp [matrix,k,L,ht,into]
  let j₀ : Fin (r*r+1) := 0
  have hc : AnalyticAt ℂ ((fiber r).M.chart j₀ ∘ L) 0 := by
    have hl : AnalyticAt ℂ (fun t => (Fin.cons 1 (pack (F t)) : Vec (r*r+1))) 0 := by
      refine analyticAt_pi_iff.mpr fun i => Fin.cases ?_ (fun l => ?_) i
      · simpa only [Fin.cons_zero] using (analyticAt_const : AnalyticAt ℂ (fun _ : Vec e => (1:ℂ)) 0)
      simp only [Fin.cons_succ]
      exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF (finProdFinEquiv.symm l).1) (finProdFinEquiv.symm l).2
    apply hl.congr
    filter_upwards [hu] with t ht
    simp only [Function.comp_apply,L,dif_pos ht,into]
    symm
    exact AffinePrincipal.chart_into (determinant r) _
  obtain ⟨i, hi, hgi⟩ := hg
  refine ⟨k, ⟨Segre.index i j₀, ?_, ?_⟩, rfl, hm⟩
  · exact hi.mono fun t ht => (B.M.segre_nonzero_iff (fiber r).M).mpr ⟨ht, AffinePrincipal.nonzero _ _⟩
  exact (Segre.analyticAt_tensor hgi hc).congr
    (.of_forall fun t => (B.M.segre_chart (fiber r).M (k t) i j₀).symm)

theorem immersive_of_project {k : Vec e → (space B r).X} (hk : (space B r).M.Plot k)
    (hi : Immersive (B := B) (project ∘ k)) : Immersive (B := space B r) k := by
  obtain ⟨i, hi, hinj⟩ := hi
  let j := Segre.index i (0 : Fin (r*r+1))
  have hj : (space B r).M.rep (k 0) j ≠ 0 :=
    (B.M.segre_nonzero_iff (fiber r).M).mpr ⟨hi, AffinePrincipal.nonzero _ _⟩
  let p := (space B r).M.chart j ∘ k
  have hp : AnalyticAt ℂ p 0 := hk.analytic_chart hj
  let q : Vec (B.n*(r*r+1)) → Vec B.n := Segre.col 0
  have hq : AnalyticAt ℂ q (p 0) := Segre.analyticAt_restrict _ _
  have he : q ∘ p = B.M.chart i ∘ project ∘ k :=
    funext fun t => B.M.segre_chart_col (fiber r).M (AffinePrincipal.nonzero _ _)
  rw [← he, fderiv_comp 0 hq.differentiableAt hp.differentiableAt] at hinj
  exact ⟨j, hj, fun _ _ h => hinj (congrArg (fderiv ℂ q (p 0)) h)⟩

/-- The graph of an invertible analytic matrix germ over an immersed plot
is again an immersed plot. -/
theorem exists_graph (hg : B.M.Plot g) (hi : Immersive g) {F : Vec e → Mat r}
    (hF : AnalyticAt ℂ F 0) (hd : (F 0).det ≠ 0) :
    ∃ k : Vec e → (space B r).X, (space B r).M.Plot k ∧ Immersive (B := space B r) k ∧
      project ∘ k = g ∧ ∀ᶠ t in 𝓝 0, matrix (k t) = F t := by
  obtain ⟨k, hk, he, hm⟩ := graph_of_plot hg hF hd
  exact ⟨k, hk, immersive_of_project hk (he.symm ▸ hi), he, hm⟩

end
end ZilberPink.Coordinates.HorizontalDimension.SolutionGraph

/-!
## The graph of a period flag in lowering coordinates

In the splitting frame at the center, require the variable matrix to
be block unipotent with off-diagonal entries only in strictly lowering
positions. This condition is algebraic, and two such frames giving the
same flag coincide.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.SolutionGraph

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r e : ℕ} {a : Fin r → ℤ} {C S T : Mat r}

def Normalized (a : Fin r → ℤ) (C T : Mat r) : Prop :=
  ∀ i j, a j ≤ a i → (C⁻¹ * T) i j = (1 : Mat r) i j

theorem Normalized.unique (hs : Normalized a C S) (ht : Normalized a C T)
    (hc : C.det ≠ 0) (hS : S.det ≠ 0) (hT : T.det ≠ 0)
    (he : ∀ p, step a S p = step a T p) : S = T := by
  have hu := isUnit_iff_ne_zero.mpr hc
  have hd (D : Mat r) (hD : D.det ≠ 0) : (C⁻¹ * D).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (C.isUnit_nonsing_inv_det hu).ne_zero hD
  have hh := LowerGauge.eq_of_lower_step_eq hc (hd S hS) (hd T hT) hs ht
    (by simpa only [mul_nonsing_inv_cancel_left _ _ hu] using he)
  simpa only [mul_nonsing_inv_cancel_left _ _ hu] using congrArg (C * ·) hh

/-- On the slice, a product point is determined by its projection and its flag. -/
theorem normalized_ext {x y : (space B r).X} (hc : C.det ≠ 0)
    (hx : Normalized a C (matrix x)) (hy : Normalized a C (matrix y))
    (hp : project x = project y) (he : ∀ p, step a (matrix x) p = step a (matrix y) p) :
    x = y := by
  apply ProjectiveModel.Product.ext hp
  have h := hx.unique hy hc (unit x) (unit y) he
  have hb : AffinePrincipal.back (determinant r) x.snd = AffinePrincipal.back (determinant r) y.snd :=
    Subtype.ext ((EndHodge.unpackEquiv r).injective h)
  simpa only [AffinePrincipal.into_back] using congrArg (AffinePrincipal.into (determinant r)) hb

theorem normalized_closed (B : ModelObj) (a : Fin r → ℤ) (C : Mat r) :
    IsClosed {y : (space B r).X | Normalized a C (matrix y)} := by
  have h := (RegularMatrix.const (space B r) C⁻¹).mul (regular_matrix B r)
  simp only [Normalized, Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  have hr := h i j
  unfold Scalar at hr
  let b : AffineLine.Space ∅ := AffineLine.of ((1 : Mat r) i j) (by simp)
  convert (isClosed_singleton (x := b)).preimage hr.continuous using 1
  ext y
  change (C⁻¹ * matrix y) i j = (1 : Mat r) i j ↔ AffineLine.of ((C⁻¹ * matrix y) i j) _ = b
  exact ⟨fun he => by simp only [he, b], fun he => congrArg AffineLine.coord he⟩

/-- Represent the flag germ in lowering coordinates about the original center. -/
theorem flag_of_plot (V : Variation B.M r) {g : Vec e → B.X} (hg : B.M.Plot g) :
    ∃ k : Vec e → (space B r).X, (space B r).M.Plot k ∧ project ∘ k = g ∧
      FlagLift (B := space B r) (V.pullback (regular B r)) matrix k ∧
      matrix (k 0) = V.H (g 0) (g 0) ∧
      ∀ᶠ t in 𝓝 0, Normalized V.label (V.H (g 0) (g 0)) (matrix (k t)) := by
  let C := V.H (g 0) (g 0)
  have hc : C.det ≠ 0 := (V.polarized _ _ (V.covers (g 0))).basis
  have hp := hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0)))
  obtain ⟨R, ha, h₀, hm⟩ := V.exists_plot_gauge hg (V.covers (g 0)) rational_GL
    (hp.mono fun _ h => torus_invertible _ _ _ (V.polarized _ _ h).basis)
  let F := fun t => C * (R t)⁻¹
  have hF : AnalyticAt ℂ F 0 := by
    have hR : AnalyticAt ℂ R 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (ha i)
    let L := (LinearMap.mul ℂ (Mat r) C).toContinuousLinearMap
    exact (L.analyticAt _).comp ((analytic_inv_frame_at (by simp [h₀])).comp hR)
  have hC : F 0 = C := by simp [F, h₀]
  obtain ⟨k, hk, he, hM⟩ := graph_of_plot hg hF (by rwa [hC])
  refine ⟨k, hk, he, ?_, hM.self_of_nhds.trans hC, ?_⟩
  · filter_upwards [hm, hM] with t ht hT p
    change step V.label (matrix (k t)) p = step V.label (V.H ((project ∘ k) 0) ((project ∘ k) t)) p
    rw [he, hT]
    exact (ht.2.2.2 p).symm
  filter_upwards [hm, hM] with t ht hT
  rw [hT]
  change ∀ i j, V.label j ≤ V.label i → (C⁻¹ * (C * (R t)⁻¹)) i j = (1 : Mat r) i j
  rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc)]
  exact LowerGauge.inv_lower ht.1 ht.2.1

/-- The lifted germ records just the flag in the central big cell.
Its projection is the given plot, and the lift is still immersive. -/
theorem exists_flag_lift (V : Variation B.M r) {g : Vec e → B.X}
    (hg : B.M.Plot g) (hi : Immersive g) :
    ∃ k : Vec e → (space B r).X, (space B r).M.Plot k ∧ Immersive (B := space B r) k ∧
      project ∘ k = g ∧ FlagLift (B := space B r) (V.pullback (regular B r)) matrix k ∧
      matrix (k 0) = V.H (g 0) (g 0) ∧
      ∀ᶠ t in 𝓝 0, Normalized V.label (V.H (g 0) (g 0)) (matrix (k t)) := by
  obtain ⟨k, hk, he, hl, h₀, hn⟩ := flag_of_plot V hg
  exact ⟨k, hk, immersive_of_project hk (he.symm ▸ hi), he, hl, h₀, hn⟩

end
end ZilberPink.Coordinates.HorizontalDimension.SolutionGraph

/-!
## Recovering the normalized flag from regular grading coordinates

Conjugating the fixed diagonal by the tautological matrix defines a
regular function on the product. On the normalization locus this function
and the base point determine the flag frame uniquely.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.SolutionGraph

open Matrix EndHodge
open private LowerGauge.eq_steps from ZilberPink.FlagSlice
noncomputable section

variable {B : ModelObj} {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {C S T : Mat r}

theorem Normalized.reverse (h : Normalized a C T) (hC : C.det ≠ 0) (hT : T.det ≠ 0) :
    Normalized a T C := by
  have hu := isUnit_iff_ne_zero.mpr hC
  have hd : (C⁻¹ * T).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (C.isUnit_nonsing_inv_det hu).ne_zero hT
  have he := LowerGauge.inv_lower hd h
  rwa [Matrix.mul_inv_rev, C.nonsing_inv_nonsing_inv hu] at he

private theorem steps_of_grade (hS : S.det ≠ 0) (hT : T.det ≠ 0)
    (he : grade w a S = grade w a T) : ∀ p, step a S p = step a T p := by
  let D := Matrix.diagonal (fun j => ((2 * a j - w : ℤ) : ℂ))
  have hh : D * (S⁻¹ * T) = (S⁻¹ * T) * D := by
    have h := congrArg (fun X => S⁻¹ * X * T) he
    simpa only [grade, mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hS),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT), mul_one] using h
  apply LowerGauge.eq_steps hS hT
  intro i j hij
  have h := congrFun (congrFun hh i) j
  simp only [D, diagonal_mul, mul_diagonal] at h
  by_contra hn
  have ht : ((2 * a i - w : ℤ) : ℂ) = ((2 * a j - w : ℤ) : ℂ) :=
    mul_right_cancel₀ hn (h.trans (mul_comm ..))
  have : 2 * a i - w = 2 * a j - w := Int.cast_injective ht
  omega

def coordinates (w : ℤ) (a : Fin r → ℤ) (C : Mat r) (y : (space B r).X) : Vec (r*r) :=
  pack (grade w a (matrix y) - grade w a C)

theorem coordinates_regular (B : ModelObj) (w : ℤ) (a : Fin r → ℤ) (C : Mat r) (i : Fin (r*r)) :
    Scalar (space B r) (fun y => coordinates w a C y i) := by
  let D := Matrix.diagonal (fun j => ((2 * a j - w : ℤ) : ℂ))
  have h := regular_matrix B r
  have ht := (h.mul (RegularMatrix.const _ D)).mul (h.inv unit)
  let j := (finProdFinEquiv.symm i).1
  let k := (finProdFinEquiv.symm i).2
  change Scalar (space B r) (fun y => grade w a (matrix y) j k - grade w a C j k)
  simp only [sub_eq_add_neg]
  exact (ht j k).add (Scalar.const _ _)

theorem normalized_injOn (B : ModelObj) (w : ℤ) (a : Fin r → ℤ) (C : Mat r) (hC : C.det ≠ 0) :
    Set.InjOn (fun y : (space B r).X => (project y, coordinates w a C y))
      {y | Normalized a C (matrix y)} := by
  intro x hx y hy he
  have hd : coordinates w a C x = coordinates w a C y := congrArg Prod.snd he
  have hh : grade w a (matrix x) = grade w a (matrix y) := by
    simpa only [coordinates, unpack_pack, sub_left_inj] using congrArg unpack hd
  exact normalized_ext hC hx hy (congrArg Prod.fst he) (steps_of_grade (unit x) (unit y) hh)

end
end ZilberPink.Coordinates.HorizontalDimension.SolutionGraph
