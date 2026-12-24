import ZilberPink.PeriodBounds.FlagEquation
import ZilberPink.FlatFlag
import ZilberPink.CompactCounts.Dependence
import ZilberPink.CompactCounts.Tangent
import ZilberPink.PeriodBounds.FlagLine
import ZilberPink.GenericFilter
import ZilberPink.BKUJointRestriction

/-!
# Detecting period movement on immersed germs

Use projective flag lines to test nonconstancy and to select simultaneous
nonzero differentials for finitely many variations.
-/

/-! ## Motion of the distinguished column of a period equation -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Matrix
open scoped Topology
noncomputable section

variable {B : ModelObj} {r d : ℕ} {V : Variation B.M r} {g : Vec d → B.X}

theorem FlagEquation.column (P : FlagEquation B V) (hg : B.M.Plot g) :
    ∀ᶠ t in 𝓝 0, ∃ c : ℂ, c ≠ 0 ∧ FlagLine.generator V.label (V.H (g 0) (g t)) =
      c • P.I (g 0) ((P.F (g 0) (g t)).mulVec (Pi.single P.col 1)) := by
  classical
  let S := fun y => if y ∈ V.patch (g 0) then V.H (g 0) y else 1
  have hu (y) : (S y).det ≠ 0 := by
    by_cases h : y ∈ V.patch (g 0)
    · simpa only [S, if_pos h] using (V.polarized _ _ h).basis
    simp [S,h]
  have he : ∀ᶠ t in 𝓝 0, S (g t) = V.H (g 0) (g t) :=
    (hg.eventually_of_near (V.openPatch _ _ (V.covers _))).mono fun _ ht => if_pos ht
  have hl : FlagLift V S g := he.mono fun _ ht _ => by rw [ht]
  filter_upwards [he,P.incidence hu hg hl] with t ht h
  obtain ⟨hv,c,hc⟩ := h
  rw [hc, map_smul] at hv
  rw [← ht]
  refine ⟨c, ?_, hv.symm⟩
  rintro rfl
  exact FlagLine.ne_zero V.label (hu _) (hv.symm.trans (zero_smul ..))

theorem period_line_constant (V : Variation B.M r) {Y : Subvariety B.X}
    (hg : B.M.Plot g) (hy : Locus g Y) (hp : V.data.p Y ≤ 0) :
    ∀ᶠ t in 𝓝 0, ∃ c : ℂ, FlagLine.generator V.label (V.H (g 0) (g t)) =
      c • FlagLine.generator V.label (V.H (g 0) (g 0)) := by
  have h₀ := V.covers (g 0)
  have hz := V.eventually_step_eq_of_period_zero (le_antisymm hp (Int.natCast_nonneg _)) hg hy.lands h₀
  filter_upwards [hz,hg.eventually_of_near (V.openPatch _ _ h₀)] with t ht hu
  obtain ⟨c,_,he⟩ := FlagLine.proportional V.label (V.polarized _ _ h₀).basis
    (V.polarized _ _ hu).basis (fun p => (ht p).symm)
  exact ⟨c,he⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Orbit dimension after a linear projection of the Plücker line

The frame upstairs need not vary continuously. At each sample, test
stationarity of its flag by field derivations that kill fixed coefficients.
Stationarity passes to its nonzero projective image.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter Matrix ArithmeticDerivation Module GradeProjection EndHodge SolutionGraph
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}

private theorem polynomial_velocity (p : MatrixWords.Pol r) :
    ∃ D : Set ℂ, D.Finite ∧ ∀ δ ∈ fixing D, ∀ H : Mat r,
      HasDerivAt (fun t : ℂ => MatrixWords.eval (H + t • δ.mat H) p) (δ (MatrixWords.eval H p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      refine ⟨{c}, finite_singleton _, fun δ hδ H => ?_⟩
      simp only [MatrixWords.eval, MvPolynomial.eval_C, hδ c (mem_singleton _)]
      exact hasDerivAt_const 0 c
  | add p q hp hq =>
      obtain ⟨D, hd, hp⟩ := hp
      obtain ⟨E, he, hq⟩ := hq
      refine ⟨D ∪ E, hd.union he, fun δ hδ H => ?_⟩
      simp only [map_add]
      exact (hp δ (fun z hz => hδ z (.inl hz)) H).fun_add (hq δ (fun z hz => hδ z (.inr hz)) H)
  | mul_X p i hp =>
      obtain ⟨D, hd, hp⟩ := hp
      refine ⟨D, hd, fun δ hδ H => ?_⟩
      have hh : HasDerivAt (fun t : ℂ => (H + t • δ.mat H) i.1 i.2) (δ (H i.1 i.2)) 0 := by
        simpa [mat] using ((hasDerivAt_id (0:ℂ)).mul_const (δ (H i.1 i.2))).const_add (H i.1 i.2)
      simpa [MatrixWords.eval, δ.leibniz, mul_comm, add_comm] using (hp δ hδ H).fun_mul hh

open private FlagLine.derivative from ZilberPink.PeriodBounds.FlagLine in
private theorem stationary (w : ℤ) (a : Fin r → ℤ) :
    ∃ D : Set ℂ, D.Finite ∧ ∀ δ ∈ fixing D, ∀ H : Mat r, H.det ≠ 0 →
      (δ.mat (grade w a H) ∈ parabolicSpace a H ↔
        ∃ c : ℂ, δ ∘ FlagLine.generator a H = c • FlagLine.generator a H) := by
  choose p hp using FlagLine.generator_polynomial a
  choose D hd hD using fun i => polynomial_velocity (p i)
  refine ⟨⋃ i, D i, finite_iUnion hd, fun δ hδ H hh => ?_⟩
  let X := δ.mat H * H⁻¹
  have he (t : ℂ) : (1 + t • X) * H = H + t • δ.mat H := by
    rw [Matrix.add_mul, one_mul, Matrix.smul_mul, show X = δ.mat H * H⁻¹ from rfl,
      mul_assoc, nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hh), mul_one]
  have hv : HasDerivAt (fun t : ℂ => FlagLine.generator a ((1 + t • X) * H))
      (δ ∘ FlagLine.generator a H) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    simp only [Function.comp_apply, he, hp]
    exact hD i δ (fun z hz => hδ z (mem_iUnion_of_mem i hz)) H
  rw [hv.unique (FlagLine.derivative a H X), FlagLine.stabilizer a hh, ← grade_derivative δ hh,
    bracket_mem_parabolic_iff w a hh, Submodule.neg_mem_iff]

private theorem projected_stationary {n : ℕ} (A : Vec n →ₗ[ℂ] Vec n)
    (δ : ArithmeticDerivation) (hA : δ.mat (LinearMap.toMatrix' A) = 0)
    {u v : Vec n} (hv : v ≠ 0) (h : ∃ c : ℂ, v = c • A u)
    (hu : ∃ a : ℂ, δ ∘ u = a • u) : ∃ b : ℂ, δ ∘ v = b • v := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨c,rfl⟩ := h
  have hc : c ≠ 0 := by rintro rfl; exact hv (zero_smul ..)
  have hd (i) : δ (A u i) = a * A u i := by
    rw [← LinearMap.toMatrix'_mulVec A u]
    simp only [mulVec, dotProduct, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hm : δ (LinearMap.toMatrix' A i j) = 0 := congrFun (congrFun hA i) j
    have he : δ (u j) = a * u j := congrFun ha j
    simp only [δ.leibniz, he, hm, smul_eq_mul, mul_zero, add_zero, mul_left_comm]
  refine ⟨δ c / c + a, funext fun i => ?_⟩
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, δ.leibniz, hd]
  field_simp
  ring

open private directions_quotient from ZilberPink.PointBounds.FlagRank in
private theorem projected_rank (w : ℤ) (a : Fin r → ℤ) {B : ModelObj} {C : Mat r}
    (hc : C.det ≠ 0) (A : Vec (FlagLine.size a) →ₗ[ℂ] Vec (FlagLine.size a))
    (L : Submodule ℂ (Mat r)) :
    ∃ D : Set ℂ, D.Finite ∧ ∀ (y : (space B r).X) (S : Mat r), Normalized a C (matrix y) →
      S.det ≠ 0 → grade w a S ∈ L →
      (∃ c : ℂ, FlagLine.generator a (matrix y) = c • A (FlagLine.generator a S)) →
      finrank ℂ (directions D (coordinates w a C y)) ≤ (Filtered.rank (parabolicSpace a S) L).toNat := by
  obtain ⟨E,hE,he⟩ := stationary w a
  let D := E ∪ FlagGerm.coefficients L ∪ range (pack C) ∪ range (pack (LinearMap.toMatrix' A))
  refine ⟨D, ((hE.union (FlagGerm.finite_coefficients L)).union (finite_range _)).union (finite_range _),
    fun y S hn hs hg h => ?_⟩
  refine directions_quotient (a := a) D (grade w a S) _ hs L
    (fun δ hδ => FlagGerm.derivative_mem L (fun _ hx => .inl (.inl (.inr hx))) hδ hg) ?_
  intro δ hδ hm
  have hC : δ.mat C = 0 := by
    ext i j
    exact hδ _ (.inl (.inr ⟨Segre.index i j, pack_index C i j⟩))
  have hA : δ.mat (LinearMap.toMatrix' A) = 0 := by
    ext i j
    exact hδ _ (.inr ⟨Segre.index i j, pack_index _ i j⟩)
  specialize he δ (fun _ hx => hδ _ (.inl (.inl (.inl hx))))
  have ht := SolutionGraph.unit y
  have hv := (he _ ht).mpr (projected_stationary A δ hA (FlagLine.ne_zero a ht) h ((he S hs).mp hm))
  let R := (matrix y)⁻¹ * C
  have hr : R.det ≠ 0 := by
    rw [show R = (matrix y)⁻¹ * C from rfl, det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr ht)).ne_zero hc
  have hR : C * R⁻¹ = matrix y := by
    rw [show R = (matrix y)⁻¹ * C from rfl, Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),
      mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc)]
  have hz := FlagGerm.stationary_gauge δ hc ht hr (hn.reverse hc ht) (by rw [hR]; exact fun _ => rfl) hC hv
  have hM : δ.mat (matrix y) = 0 := by simp [← hR, δ.mat_mul, δ.mat_inv hr, hC, hz]
  have hy : δ.mat (grade w a (matrix y) - grade w a C) = 0 := by
    rw [δ.mat_sub, FlagGerm.fixed_grade δ ht hM, FlagGerm.fixed_grade δ hc hC, sub_zero]
  funext k
  obtain ⟨i,j,rfl⟩ := exists_index k
  change δ (pack (grade w a (matrix y) - grade w a C) (Segre.index i j)) = 0
  rw [pack_index]
  exact congrFun (congrFun hy i) j

/-- Bound the monodromy orbit by the dimension of an incidence in the
source of a fixed linear map on flag coordinates. No injectivity of
the map or Lie closure of the subspace is required. -/
theorem period_image_bound {B : ModelObj} {d : ℕ} (V : Variation B.M r)
    {g : Vec d → B.X} {Y : Subvariety B.X} (hg : B.M.Plot g) (hi : Immersive g) (hy : Locus g Y)
    (A : Vec (FlagLine.size V.label) →ₗ[ℂ] Vec (FlagLine.size V.label))
    (L : Submodule ℂ (Mat r)) {q : ℤ}
    (h : ∀ᶠ t in 𝓝 0, ∃ S : Mat r, S.det ≠ 0 ∧ grade V.weight V.label S ∈ L ∧
      Filtered.rank (parabolicSpace V.label S) L ≤ q ∧
      ∃ c : ℂ, FlagLine.generator V.label (V.H (g 0) (g t)) = c • A (FlagLine.generator V.label S))
    (P : SmoothPiece B Y) (x : P.B.X) :
    (d : ℤ) + (V.pullback P.regular).monodromyOrbitRank x ≤ sdim Y + q := by
  obtain ⟨k,Z,hk,hg',hl,_,hz,he,hn,hr⟩ := period_graph V hg hi hy
  let C := V.H (g 0) (g 0)
  have hc : C.det ≠ 0 := (V.polarized _ _ (V.covers _)).basis
  obtain ⟨D,hD,hd⟩ := projected_rank (B := B) V.weight V.label hc A L
  let z := coordinates V.weight V.label C ∘ k
  have ha : AnalyticAt ℂ z 0 :=
    analyticAt_pi_iff.mpr fun i => (coordinates_regular B V.weight V.label C i).analytic hk
  have hp := hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0)))
  have hh : ∀ᶠ t in 𝓝 0, finrank ℂ (directions D (z t)) ≤ q.toNat := by
    filter_upwards [hp, h, hl, hz.lands] with t ht hs hf hZ
    obtain ⟨S,hS,hL,hq,c,hw⟩ := hs
    change ∀ j, step V.label (matrix (k t)) j = step V.label (V.H ((project ∘ k) 0) ((project ∘ k) t)) j at hf
    rw [hg'] at hf
    obtain ⟨a,_,hv⟩ := FlagLine.proportional V.label (V.polarized _ _ ht).basis
      (SolutionGraph.unit (k t)) (fun j => (hf j).symm)
    rw [hw, smul_smul] at hv
    exact (hd _ _ (hn _ hZ) hS hL ⟨_,hv⟩).trans (Int.toNat_le_toNat hq)
  obtain ⟨U,hu,b,hb⟩ := DimAtMost.of_directions ha hD hh
  let T := U ∩ k ⁻¹' (Z : Set (space B r).X)
  have hT : T ∈ 𝓝 0 := inter_mem hu hz.lands
  have he' : closure (k '' T) = (Z : Set (space B r).X) :=
    (closure_minimal (image_subset_iff.mpr inter_subset_right) Z.isClosed).antisymm
      (hz.minimal _ isClosed_closure (Filter.mem_of_superset hT fun _ ht => subset_closure ⟨_,ht,rfl⟩))
  have hq : 0 ≤ q := by
    obtain ⟨S,_,_,hs,_⟩ := h.self_of_nhds
    exact (Filtered.rank_nonneg _ _).trans hs
  refine (hr P x).trans ?_
  rw [← he, ← Int.toNat_of_nonneg hq]
  apply sdim_le_add_of_dependent (b := b) (regular B r) (coordinates_regular B V.weight V.label C)
    ((normalized_injOn B V.weight V.label C hc).mono hn) he'
  intro J hJ
  obtain ⟨f,hf,hn,hv,hf'⟩ := hb J hJ
  refine ⟨f,hf,hn,hv,?_⟩
  rintro ⟨_,t,ht,rfl⟩
  exact hf' ⟨t,ht.1⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Local holomorphic tests for motion of a Hodge flag -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Matrix Function Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r k n : ℕ}

private def ratio (i : Fin n) (u : Vec n) := (u i)⁻¹ • u

private theorem ratio_smul (i : Fin n) (u : Vec n) {c : ℂ} (hc : c ≠ 0) :
    ratio i (c • u) = ratio i u := by
  unfold ratio
  rw [Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

private theorem ratio_eq (i : Fin n) {u v : Vec n} (hu : u i ≠ 0) :
    ratio i u = ratio i v ↔ ∃ c : ℂ, u = c • v := by
  constructor
  · intro h
    refine ⟨u i * (v i)⁻¹, ?_⟩
    rw [← smul_smul, ← ratio, ← h, ratio, smul_smul, mul_inv_cancel₀ hu, one_smul]
  rintro ⟨c, rfl⟩
  exact ratio_smul i v (left_ne_zero_of_mul hu)

variable (V : Variation B.M r)

private def line (x y : B.X) := FlagLine.generator V.label (V.H x y)

/-- Ratios are analytic along plots even when the pointwise splitting is
not holomorphic. Compute them in a holomorphic filtration frame. -/
private theorem plot_ratio {x : B.X} {g : Vec k → B.X} (hg : B.M.Plot g)
    (hx : g 0 ∈ V.patch x) (i : Fin (FlagLine.size V.label)) (hi : line V x (g 0) i ≠ 0) :
    AnalyticAt ℂ (fun t => ratio i (line V x (g t))) 0 ∧
      ∀ᶠ t in 𝓝 0, line V x (g t) i ≠ 0 := by
  have hp := hg.eventually_of_near (V.openPatch x _ hx)
  obtain ⟨S, hS⟩ := V.transversality x k g hg hp
  have ha : AnalyticAt ℂ S 0 := analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mpr (hS.analytic j)
  let u := FlagLine.generator V.label ∘ S
  have hu : AnalyticAt ℂ u 0 := (FlagLine.analyticAt V.label _).comp ha
  have he : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, c ≠ 0 ∧ line V x (g t) = c • u t := by
    filter_upwards [hp, hS.flags] with t ht h
    exact FlagLine.proportional V.label h.1 (V.polarized _ _ ht).basis h.2
  have hn : u 0 i ≠ 0 := by
    obtain ⟨c, _, h⟩ := he.self_of_nhds
    rw [h, Pi.smul_apply, smul_eq_mul] at hi
    exact right_ne_zero_of_mul hi
  have hv := analyticAt_pi_iff.mp hu i
  refine ⟨((hv.inv hn).smul hu).congr ?_, ?_⟩
  · filter_upwards [he] with t ht
    obtain ⟨c, hc, h⟩ := ht
    change ratio i (u t) = ratio i (line V x (g t))
    rw [h, ratio_smul i _ hc]
  filter_upwards [he, hv.continuousAt.eventually_ne hn] with t ht ht'
  obtain ⟨c, hc, h⟩ := ht
  rw [h, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero hc ht'

private theorem line_change {x : B.X} {g : Vec k → B.X} (hg : B.M.Plot g)
    (hx : g 0 ∈ V.patch x) :
    ∃ T : Mat (FlagLine.size V.label), Injective T.mulVec ∧
      ∀ᶠ t in 𝓝 0, ∃ c : ℂ, c ≠ 0 ∧ line V x (g t) = c • T.mulVec (line V (g 0) (g t)) := by
  let E := V.transition hx (V.covers (g 0))
  refine ⟨FlagLine.rep V.label E.l, mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (FlagLine.det_ne V.label E.det_left_ne_zero))), ?_⟩
  filter_upwards [hg.eventually_of_near (V.openPatch x _ hx),
    hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0))),
    hg.eventually_of_near (V.locallyConstant _ _ _ hx (V.covers (g 0)))] with t ht ht' hh
  have hd : (V.transition ht ht').l = E.l := congrArg (fun M => M.map (Int.castRingHom ℂ)) hh
  have h (p) : step V.label (E.l * V.H (g 0) (g t)) p = step V.label (V.H x (g t)) p := by
    rw [← hd]
    exact (columnSpace_mul ..).trans (V.transition_step ht ht' p)
  have hu : (E.l * V.H (g 0) (g t)).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero E.det_left_ne_zero (V.polarized _ _ ht').basis
  simpa only [line, FlagLine.generator_mul] using
    FlagLine.proportional V.label hu (V.polarized _ _ ht).basis h

/-- One affine Plücker chart tests motion at every nearby center, including
plots written in the marking of the new center. -/
theorem exists_motion_test (x : B.X) :
    ∃ b : B.X → Vec (FlagLine.size V.label), B.M.Near x (fun y =>
      ∀ {k : ℕ} (g : Vec k → B.X), B.M.Plot g → g 0 = y →
        AnalyticAt ℂ (b ∘ g) 0 ∧ ((∀ᶠ t in 𝓝 0, b (g t) = b (g 0)) ↔
          (∀ᶠ t in 𝓝 0, ∃ c : ℂ, FlagLine.generator V.label (V.H (g 0) (g t)) =
            c • FlagLine.generator V.label (V.H (g 0) (g 0))))) := by
  obtain ⟨i, hi⟩ : ∃ i, line V x x i ≠ 0 := by
    by_contra! h
    exact FlagLine.ne_zero V.label (V.polarized x x (V.covers x)).basis (funext h)
  have hn : B.M.Near x (fun y => line V x y i ≠ 0) := by
    obtain ⟨L⟩ := B.smooth.2.exists_local_plot x
    apply L.near_of_eventually
    exact (plot_ratio V L.plot (by rw [L.center]; exact V.covers x) i (by rwa [L.center])).2
  refine ⟨fun y => ratio i (line V x y), ((V.openPatch x x (V.covers x)).and hn).mono ?_⟩
  rintro y ⟨hy, hn⟩ k g hg rfl
  obtain ⟨ha, hm⟩ := plot_ratio V hg hy i hn
  obtain ⟨T, hT, he⟩ := line_change V hg hy
  refine ⟨ha, eventually_congr ?_⟩
  obtain ⟨u, hu, h₀⟩ := he.self_of_nhds
  filter_upwards [he, hm] with t ht hm
  obtain ⟨c, hc, ht⟩ := ht
  rw [ht, Pi.smul_apply, smul_eq_mul] at hm
  change ratio i (line V x (g t)) = ratio i (line V x (g 0)) ↔
    ∃ z : ℂ, line V (g 0) (g t) = z • line V (g 0) (g 0)
  rw [ht, h₀, ratio_smul i _ hc, ratio_smul i _ hu, ratio_eq i (right_ne_zero_of_mul hm)]
  exact exists_congr fun z => by rw [← mulVec_smul, hT.eq_iff]

open ComplexGerms

/-- Finitely many nonconstant analytic germs have nonzero differentials
simultaneously arbitrarily close to their common center. -/
theorem all_move_frequently {I : Type} [Finite I] {c : I → ℕ} {a : ∀ i, Vec k → Vec (c i)}
    (ha : ∀ i, AnalyticAt ℂ (a i) 0) (hm : ∀ i, ¬ ∀ᶠ t in 𝓝 0, a i t = a i 0) :
    ∃ᶠ t in 𝓝 0, ∀ i, fderiv ℂ (a i) t ≠ 0 := by
  have h (i) : ∀ᶠ t in generic 0, fderiv ℂ (a i) t ≠ 0 := by
    let e := (Module.finBasis ℂ (Vec k →L[ℂ] Vec (c i))).equivFun.toContinuousLinearEquiv
    have hd := (e.analyticAt _).comp (ha i).fderiv
    obtain ⟨j, hj⟩ : ∃ j, ∃ᶠ t in 𝓝 0, e (fderiv ℂ (a i) t) j ≠ 0 := by
      by_contra! hn
      apply hm i
      have hz : ∀ᶠ t in 𝓝 0, fderiv ℂ (a i) t = 0 := by
        filter_upwards [eventually_all.mpr hn] with t ht
        exact e.injective ((funext ht).trans (map_zero e).symm)
      obtain ⟨ε, hε, hh⟩ := Metric.mem_nhds_iff.mp ((ha i).eventually_analyticAt.and hz)
      filter_upwards [Metric.ball_mem_nhds 0 hε] with t ht
      exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
        (fun _ hu => (hh hu).1.differentiableAt.differentiableWithinAt) (fun _ hu => (hh hu).2)
        ht (Metric.mem_ball_self hε)
    refine ⟨_, analyticAt_pi_iff.mp hd j, hj, Eventually.of_forall fun t ht hz => ?_⟩
    exact ht (by simp [hz])
  exact (eventually_all.mpr h).frequently.filter_mono generic_le_nhds

end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter GradeProjection GradingProjector
open scoped Topology
noncomputable section

variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r) {Z : Subvariety B.X} {g : Vec d → B.X}

/-- A projectively constant flag forces a loss of at least the period
dimension in the number of parameters of an immersed germ. -/
theorem period_line_nonconstant (hg : B.M.Plot g) (hi : Immersive g) (hz : Locus g Z)
    (hd : sdim Z < (d:ℤ) + V.data.p Z) :
    ¬ (∀ᶠ t in 𝓝 0, ∃ c : ℂ, FlagLine.generator V.label (V.H (g 0) (g t)) =
      c • FlagLine.generator V.label (V.H (g 0) (g 0))) := by
  intro h
  let C := V.H (g 0) (g 0)
  have hc : C.det ≠ 0 := (V.polarized _ _ (V.covers _)).basis
  let P := AnchorSpread.piece B Z
  have hb := period_image_bound V hg hi hz LinearMap.id (parabolicSpace V.label C) (q := 0)
    (h.mono fun _ ht => ⟨C, hc, EndHodge.parabolic_of_commute_grade hc _ rfl,
      (Filtered.rank_eq_zero_of_le le_rfl).le, ht⟩) P (Classical.arbitrary P.B.X)
  change (d:ℤ) + V.restrictedMonodromyRank Z ≤ sdim Z + 0 at hb
  have hp := (V.restrictedMonodromyRank_bounds Z).1
  omega

end
end ZilberPink.Coordinates.HorizontalDimension
