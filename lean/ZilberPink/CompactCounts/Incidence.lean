import ZilberPink.CompactCounts.Dependence
import ZilberPink.CompactCounts.Tangent
import ZilberPink.PeriodBounds.JointGraph

/-!
# Closed incidence with the flag parabolic

Conjugate the operator on endomorphisms into the flag frame and
test it on a fixed basis of the standard parabolic. The resulting
columns vary regularly wherever the frame is invertible.
-/

namespace ZilberPink.Coordinates.GradeProjection

open Matrix Set Module EndHodge HorizontalDimension
noncomputable section

variable {r : ℕ} (a : Fin r → ℤ)

private theorem in_frame {H : Mat r} (hh : H.det ≠ 0) (X : Mat r) :
    X ∈ parabolicSpace a H ↔ H⁻¹ * X * H ∈ parabolicSpace a 1 := by
  rw [← OrbitLoss.filtrationSpace_zero a hh,
    ← OrbitLoss.filtrationSpace_zero a (show (1 : Mat r).det ≠ 0 by simp)]
  change (∀ i j, a i + 0 < a j → (H⁻¹ * X * H) i j = 0) ↔
    ∀ i j, a i + 0 < a j → ((1 : Mat r)⁻¹ * (H⁻¹ * X * H) * 1) i j = 0
  simp only [inv_one, one_mul, mul_one]

private def framedAction (P : Mat (r*r)) (H : Mat r) : parabolicSpace a 1 →ₗ[ℂ] Mat r :=
  (sandwich H⁻¹ H).comp ((action P).comp ((sandwich H H⁻¹).comp (parabolicSpace a 1).subtype))

private theorem preserves_iff_range (P : Mat (r*r)) {H : Mat r} (hh : H.det ≠ 0) :
    Preserves P a H ↔ (framedAction a P H).range ≤ parabolicSpace a 1 := by
  have hu := isUnit_iff_ne_zero.mpr hh
  constructor
  · rintro h _ ⟨X,rfl⟩
    apply (in_frame a hh _).mp
    apply h
    apply (in_frame a hh _).mpr
    change H⁻¹ * (H * X.val * H⁻¹) * H ∈ parabolicSpace a 1
    simpa only [mul_assoc, H.nonsing_inv_mul hu, mul_one, nonsing_inv_mul_cancel_left _ _ hu]
      using X.property
  intro h X hx
  apply (in_frame a hh _).mpr
  apply h
  refine ⟨⟨H⁻¹ * X * H, (in_frame a hh _).mp hx⟩, ?_⟩
  change H⁻¹ * action P (H * (H⁻¹ * X * H) * H⁻¹) * H = _
  simp only [mul_assoc, H.mul_nonsing_inv hu, mul_one, mul_nonsing_inv_cancel_left _ _ hu]

variable {C : ModelObj} {P : C.X → Mat (r*r)} {H : C.X → Mat r}

private theorem regular_action (hP : RegularMatrix C P) (hH : RegularMatrix C H) :
    RegularMatrix C (fun y => action (P y) (H y)) :=
  fun i j => Scalar.sum Finset.univ fun k _ =>
    (hP (Segre.index i j) k).mul (hH (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

/-- Preservation of the flag parabolic is Zariski closed on any
model carrying a regular operator and a regular invertible frame. -/
theorem preserves_closed (hP : RegularMatrix C P) (hH : RegularMatrix C H)
    (hU : ∀ y, (H y).det ≠ 0) : IsClosed {y | Preserves (P y) a (H y)} := by
  let F := parabolicSpace a 1
  let M := fun y => framedAction a (P y) (H y)
  let v := fun y => M y ∘ finBasis ℂ F
  have hi := hH.inv hU
  have hv : RegularColumns C v := fun j =>
    (hi.mul (regular_action hP ((hH.mul (RegularMatrix.const C (finBasis ℂ F j).val)).mul hi))).mul hH
  have he (y) : columnSpan v y = (M y).range := by
    change Submodule.span ℂ (range (M y ∘ finBasis ℂ F)) = _
    rw [range_comp, ← Submodule.map_span, (finBasis ℂ F).span_eq, Submodule.map_top]
  have h (y) : Preserves (P y) a (H y) ↔ columnSpan v y ≤ F := by
    rw [he]
    exact preserves_iff_range a (P y) (hU y)
  simp_rw [h]
  exact hv.closed_le F

end
end ZilberPink.Coordinates.GradeProjection

/-! ## Dimension of a complex incidence germ -/

namespace ZilberPink.Coordinates.HorizontalDimension.JointGraph

open GradeProjection EndHodge ArithmeticDerivation Set Filter Matrix Module
open scoped Topology Matrix.Norms.Elementwise
open private coordinates coordinates_regular normalized_injOn from ZilberPink.PeriodBounds.JointGraph
noncomputable section
variable {B : ModelObj} {r d q p : ℕ} {w : ℤ} {a : Fin r → ℤ}
  {K : Vec d → (space B r).X} {Z : Subvariety (space B r).X}
  {N : Submodule ℂ (Mat r)} {C : Mat r}

private theorem chart_bound (hc : C.det ≠ 0) {y : (space B r).X}
    (hn : SolutionGraph.Normalized a C (matrix y)) {H : Mat r} (hh : H.det ≠ 0)
    (he : ∀ j, step a (matrix y) j = step a H j) {A : Set ℂ}
    (hA : FlagGerm.constants C (unpackEquiv r).symm.toLinearMap ⊆ A)
    (hD : FlagGerm.coefficients N ⊆ A)
    (hN : Normalizes N (grade w a H)) (hP : Preserves (projector y) a H)
    (hd : grade w a H - grade w a C ∈ N) :
    finrank ℂ (directions A (coordinates w a C y)) ≤ finrank ℂ (directions A (pack (projector y))) +
      finrank ℂ (GradeProjection.tangent N a (grade w a H) (projector y)) := by
  have ht : IsUnit (matrix y).det := isUnit_iff_ne_zero.mpr (SolutionGraph.unit y)
  let R := (matrix y)⁻¹ * C
  have hr : R.det ≠ 0 := by
    rw [show R = (matrix y)⁻¹ * C from rfl, det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ ht).ne_zero hc
  have hs : C * R⁻¹ = matrix y := by
    rw [show R = (matrix y)⁻¹ * C from rfl, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ht,
      mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc)]
  refine (append_bound _ _ _).trans (Nat.add_le_add_left ?_ _)
  change finrank ℂ (directions (A ∪ range (pack (projector y)))
    ((unpackEquiv r).symm.toLinearMap (grade w a (matrix y) - grade w a C))) ≤ _
  rw [← hs]
  exact directions_le hc hh hr (hn.reverse hc (SolutionGraph.unit y)) (by rw [hs]; exact fun l => (he l).symm)
    (hA.trans subset_union_left) (hD.trans subset_union_left) hN subset_union_right hP hd

theorem complex_upper (hk : (space B r).M.Plot K) (hz : Locus (B := space B r) K Z)
    (hc : C.det ≠ 0) (hn : ∀ y ∈ (Z : Set (space B r).X), SolutionGraph.Normalized a C (matrix y))
    (hdep : DimAtMost (𝓝 0) (fun t => pack (projector (K t))) q)
    (hm : ∀ᶠ t in 𝓝 0, ∃ H : Mat r, H.det ≠ 0 ∧
      (∀ j, step a (matrix (K t)) j = step a H j) ∧ Normalizes N (grade w a H) ∧
      Preserves (projector (K t)) a H ∧ grade w a H - grade w a C ∈ N ∧
      finrank ℂ (GradeProjection.tangent N a (grade w a H) (projector (K t))) ≤ p) :
    sdim Z ≤ sdim ((regular B r).imageClosure Z) + (q + p : ℕ) := by
  obtain ⟨A,hA,hr⟩ := hdep.exists_constants
  let D := A ∪ (FlagGerm.constants C (unpackEquiv r).symm.toLinearMap ∪ FlagGerm.coefficients N)
  have hD : D.Finite := hA.union ((FlagGerm.finite_constants _ _).union (FlagGerm.finite_coefficients _))
  let z := coordinates w a C ∘ K
  have ha : AnalyticAt ℂ z 0 := analyticAt_pi_iff.mpr fun i => (coordinates_regular B w a C i).analytic hk
  have h : ∀ᶠ t in 𝓝 0, finrank ℂ (directions D (z t)) ≤ q+p := by
    filter_upwards [hr, hm, hz.lands] with t hr hm ht
    obtain ⟨H,hh,he,hn',hP,hd,hp⟩ := hm
    have h₁ := chart_bound (A := D) hc (hn _ ht) hh he
      (subset_union_left.trans subset_union_right) (subset_union_right.trans subset_union_right) hn' hP hd
    have h₂ := Submodule.finrank_mono (directions_anti (show A ⊆ D from subset_union_left) (pack (projector (K t))))
    exact h₁.trans (add_le_add (h₂.trans hr) hp)
  obtain ⟨U, hu, b, hb⟩ := DimAtMost.of_directions ha hD h
  let V := U ∩ K ⁻¹' (Z : Set (space B r).X)
  have hV : V ∈ 𝓝 0 := inter_mem hu hz.lands
  have he : closure (K '' V) = (Z : Set (space B r).X) :=
    (closure_minimal (image_subset_iff.mpr inter_subset_right) Z.isClosed).antisymm
      (hz.minimal _ isClosed_closure (Filter.mem_of_superset hV fun _ ht => subset_closure ⟨_,ht,rfl⟩))
  apply sdim_le_add_of_dependent (b := b) (regular B r) (coordinates_regular B w a C)
    ((normalized_injOn B w a C hc).mono hn) he
  intro J hJ
  obtain ⟨f,hf,hd,hv,hf'⟩ := hb J hJ
  refine ⟨f,hf,hd,hv,?_⟩
  rintro ⟨_,t,ht,rfl⟩
  exact hf' ⟨t,ht.1⟩

end
end ZilberPink.Coordinates.HorizontalDimension.JointGraph

/-!
## Incidence rank from the center alone

The nearby projector matrices need only send the flag parabolic into
itself. Away from the center we assume neither idempotence, reality,
nor any Hodge or optimality condition.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.JointGraph
open GradeProjection EndHodge Set Filter Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {B : ModelObj} {r d q : ℕ} {V : Variation B.M r}
  {k : Vec d → (space B r).X} {Z : Subvariety (space B r).X}

theorem incidence_dimension (hk : (space B r).M.Plot k) (hz : Locus (B := space B r) k Z)
    (hf : FlagLift (V.pullback (regular B r)) matrix k)
    (hn : ∀ y ∈ (Z : Set (space B r).X), SolutionGraph.Normalized V.label
      (V.H (project (k 0)) (project (k 0))) (matrix y))
    (hdep : DimAtMost (𝓝 0) (fun t => pack (projector (k t))) q)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (projector (k t)) V.label (V.H (project (k 0)) (project (k t))))
    (hi : let P := projector (k 0)
      let D := grade V.weight V.label (V.H (project (k 0)) (project (k 0)))
      P * P = P ∧ D ∈ fixedSpace P ∧ Normalizes (fixedSpace P) D)
    (Q : SmoothPiece B ((regular B r).imageClosure Z)) (y : Q.B.X) :
    let x := project (k 0)
    let W := (regular B r).imageClosure Z
    sdim Z + (V.data.a W - sdim W) ≤ (q : ℤ) + (V.pullback Q.regular).monodromyOrbitRank y +
      Filtered.rank (parabolicSpace V.label (V.H x x)) (fixedSpace (projector (k 0)) ⊔ V.pointLieSpace x) := by
  let W := (regular B r).imageClosure Z
  let g := project ∘ k
  let x := g 0
  let P := projector ∘ k
  let H := fun t => V.H x (g t)
  let D := fun t => grade V.weight V.label (H t)
  have hg : B.M.Plot g := (regular B r).preservesPlots hk
  have hd : ContinuousAt D 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      (V.grade_analyticAt hg (V.covers x) i j).continuousAt
  have hP : ContinuousAt P 0 := ((regular_projector B r).analytic hk).continuousAt
  have hu := hg.eventually_of_near (V.openPatch _ _ (V.covers x))
  obtain ⟨N,hN⟩ := plot_moving_loss V hg (hz.image (regular B r)) Q y
  let p := finrank ℂ (GradeProjection.tangent N V.label (D 0) (P 0))
  have hT := tangent_le N V.label hd.tendsto hP.tendsto
  have hb := (V.polarized x x (V.covers x)).basis
  have h₁ : sdim Z ≤ sdim W + (q+p : ℕ) := by
    apply complex_upper (w := V.weight) (N := N) hk hz hb hn hdep
    filter_upwards [hu, hf, hN, hp, hT] with t ht hf hN hp hr
    exact ⟨H t, (V.polarized x _ ht).basis, hf, hN.2.1, hp, hN.1, hr⟩
  let L := fixedSpace (P 0) ⊔ V.pointLieSpace x
  let F := parabolicSpace V.label (H 0)
  have h₂ : (p : ℤ) ≤ Filtered.rank F (L ⊓ N) :=
    (tangent_rank hb N hi.1 hi.2.1 hi.2.2).trans
      (Filtered.rank_mono _ (inf_le_inf_right _ le_sup_left))
  have h₃ : Filtered.rank F (L ⊓ N) + V.data.a W ≤
      (V.pullback Q.regular).monodromyOrbitRank y + Filtered.rank F L :=
    hN.self_of_nhds.2.2 (V.covers x) L le_sup_right
  change sdim Z + (V.data.a W - sdim W) ≤ (q : ℤ) + (V.pullback Q.regular).monodromyOrbitRank y +
    Filtered.rank F L
  omega

theorem incidence_rank (hk : (space B r).M.Plot k) (hz : Locus (B := space B r) k Z)
    (hf : FlagLift (V.pullback (regular B r)) matrix k)
    (hn : ∀ y ∈ (Z : Set (space B r).X), SolutionGraph.Normalized V.label
      (V.H (project (k 0)) (project (k 0))) (matrix y))
    (hdep : DimAtMost (𝓝 0) (fun t => pack (projector (k t))) q)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (projector (k t)) V.label (V.H (project (k 0)) (project (k t))))
    {Y : Subvariety B.X} (hy : ∀ᶠ t in 𝓝 0, project (k t) ∈ (Y : Set B.X))
    (ho : point (project (k 0)) ∈ optima V.data.e (inside (Y : Set B.X)))
    (he : projector (k 0) = (V.gradingProjector (project (k 0))).val)
    (hm : ¬ ∀ᶠ t in 𝓝 0, project (k t) = project (k 0))
    {j : Fin (space B r).n} (hj : (space B r).M.rep (k 0) j ≠ 0) :
    ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ ((space B r).M.chart j ∘ k) t).toLinearMap.range < q := by
  let W := (regular B r).imageClosure Z
  let x := project (k 0)
  have hw : Locus (project ∘ k) W := hz.image (regular B r)
  have hlt : point x < W := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr hw.lands.self_of_nhds) ?_
    intro h
    exact hm (hw.lands.mono fun _ hh => h.ge hh)
  have hc := ho.2 W (hw.minimal _ Y.isClosed hy) hlt
  rw [V.source_defect_point, V.source_defect_sdim] at hc
  obtain ⟨h₁,h₂,h₃,_⟩ := full_incidence (V.covers x) (V.gradingProjector x)
  obtain ⟨Q⟩ := B.exists_smoothPiece W
  obtain ⟨y, _⟩ := (whole Q.B.X).isIrreducible.1
  have h := incidence_dimension hk hz hf hn hdep hp (by rw [he]; exact ⟨h₁,h₂,h₃⟩) Q y
  dsimp only at h
  rw [he, fixedSpace_eq (V.gradingProjector x), sup_idem] at h
  change sdim Z + (V.data.a W - sdim W) ≤
    (q : ℤ) + (V.pullback Q.regular).monodromyOrbitRank y + V.pointOrbitRank (project (k 0)) at h
  have h' := lift_rank (V := V) (regular B r) (regular_matrix B r)
    SolutionGraph.unit hf hk hj hz Q y
  filter_upwards [h'] with t ht
  omega

end
end ZilberPink.Coordinates.HorizontalDimension.JointGraph

/-!
## Moving analytic germs at an optimal point

The parameter bound applies to the matrix coordinates, which need
only preserve the flag parabolic away from the center.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.JointGraph

open GradeProjection EndHodge Set Filter Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {B : ModelObj} {r d q : ℕ} {V : Variation B.M r}
  {g : Vec d → (base B r).X} {Y : Subvariety B.X}

def operator (z : (base B r).X) : Mat (r*r) := unpack (AffinePrincipal.vec _ z.snd)

theorem incidence_germ (hg : (base B r).M.Plot g) (hi : Immersive (B := base B r) g)
    (hy : ∀ᶠ t in 𝓝 0, (g t).fst ∈ (Y : Set B.X))
    (ho : point (g 0).fst ∈ optima V.data.e (inside (Y : Set B.X)))
    (he : operator (g 0) = (V.gradingProjector (g 0).fst).val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (operator (g t)) V.label (V.H (g 0).fst (g t).fst))
    (hdep : DimAtMost (𝓝 0) (fun t => pack (operator (g t))) q)
    (hm : ¬ ∀ᶠ t in 𝓝 0, (g t).fst = (g 0).fst) : d < q := by
  let U := V.pullback (B.M.regular_fst (parameters r).M)
  obtain ⟨k, hk, ⟨j,hj,hI⟩, hkg, hf, _, hn⟩ := SolutionGraph.exists_flag_lift (B := base B r) U hg hi
  subst g
  obtain ⟨Z,hz⟩ := exists_locus (B := space B r) hk
  have hs := hz.minimal _ (SolutionGraph.normalized_closed (base B r) _ _) hn
  have h := (incidence_rank (B := B) (r := r) (V := V) hk hz hf hs hdep hp hy ho he hm hj).self_of_nhds
  rw [LinearMap.finrank_range_of_inj hI, finrank_pi, Fintype.card_fin] at h
  exact h

end
end ZilberPink.Coordinates.HorizontalDimension.JointGraph
