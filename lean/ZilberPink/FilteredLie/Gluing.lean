import ZilberPink.FilteredLie.Presentation
import ZilberPink.BKUJointBlocks
import ZilberPink.SpinDimensionConjugate

/-!
# The visible moving adjoint on a finite arithmetic Zariski cover
-/

/-!
## Uniqueness of horizontal gauges on the moving adjoint

After pole removal a self-gauge is regular at the center of
the chart. If there is no invisible ideal, local rigidity makes
the gauge the identity there and hence in the function field.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix AffinePrincipal FlagJets.Recenter
open scoped Topology
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {b : (obj p hp).X}
    (D : V.MonodromySplit (obj p hp).smooth b)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ
variable {T : ArithmeticLieAtlas (hp := hp) D.moving.variation (D.E.adjointMap ℂ)} (C : LocalCharts T)
    (hi : D.flatIdeal = ⊥) {x y : part p} {X Y : Vec d → Mat D.s}
include hi

theorem self_gauge (h : Gauge (U).label (C.B x) (C.B x) X) :
    X =ᶠ[general d] (fun _ => 1) := by
  obtain ⟨E, he⟩ := h.extend
  have hn := E.A.matrix_analyticAt (E.regular _ (C.center x) (C.center x))
  have hs := PresentedAt.moving_identity D x hi (C.near x) hn
    ((C.near x).mono fun z hz => E.works z hz.mem hz.mem)
  exact he.trans (E.A.matrix_rational.eq_general RationalMat.one hs)

theorem unique_gauge (hx : Gauge (U).label (C.B x) (C.B y) X)
    (hy : Gauge (U).label (C.B x) (C.B y) Y) : X =ᶠ[general d] Y := by
  filter_upwards [self_gauge D C hi (hx.mul hy.inv), hy.on] with z he hz
  have ht : X z * (Y z)⁻¹ * Y z = 1 * Y z := congrArg (· * Y z) he
  rwa [mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz.det), mul_one, one_mul] at ht

variable (E : ∀ x y, Transition D.moving.variation.label (C.B x) (C.B y))

theorem transition_identity (x : part p) {z : Vec d} (h : z ∈ (C.B x).domain) :
    (E x x).A.matrix z = 1 :=
  matrix_eq_at (self_gauge D C hi (E x x).gauge)
    ((E x x).A.matrix_analyticAt ((E x x).regular z h h)) (fun _ _ => analyticAt_const)

theorem transition_cocycle (x y w : part p) {z : Vec d}
    (hx : z ∈ (C.B x).domain) (hy : z ∈ (C.B y).domain) (hw : z ∈ (C.B w).domain) :
    (E x y).A.matrix z * (E y w).A.matrix z = (E x w).A.matrix z := by
  have he := unique_gauge D C hi ((E x y).gauge.mul (E y w).gauge) (E x w).gauge
  exact matrix_eq_at he
    (product_analyticAt ((E x y).A.matrix_analyticAt ((E x y).regular z hx hy))
      ((E y w).A.matrix_analyticAt ((E y w).regular z hy hw)))
    ((E x w).A.matrix_analyticAt ((E x w).regular z hx hw))

theorem transition_near (h : C.overlap x y) :
    localFrame T x (coord y) * (E x y).A.matrix (coord y) =
      mark U x y y * localFrame T y (coord y) := by
  obtain ⟨G, hg, hn, he⟩ := C.adjacent D.flat_bracket h
  have ht := (E x y).regular _ h.2.2.self_of_nhds.mem (C.center y)
  rw [matrix_eq_at (unique_gauge D C hi (E x y).gauge hg)
    ((E x y).A.matrix_analyticAt ht) (G.matrix_analyticAt hn)]
  exact he

end
end ZilberPink.Coordinates.Descent

/-!
## A finite arithmetic presentation on principal opens

For each algebraic chart take pointwise frames in the native
markings. In the marking at any given point, the cocycle law
identifies the frame with a product of an analytic frame and a
regular horizontal isomorphism.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix AffinePrincipal FlagJets.Recenter
open scoped Topology
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {b : (obj p hp).X}
    (D : V.MonodromySplit (obj p hp).smooth b)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

/-- When the moving part has no flat ideal, a compatible
analytic atlas extends to a finite arithmetic Zariski cover. -/
theorem zariski_of_atlas (hi : D.flatIdeal = ⊥) (T : ArithmeticLieAtlas (hp := hp) U J) :
    Nonempty (ZariskiPresentation (hp := hp) U J) := by
  classical
  obtain ⟨C⟩ := exists_charts T
  let E := fun x y => Classical.choice (C.transitions D.flat_bracket x y)
  let F := fun (i x : part p) => localFrame T x (coord x) * (E x i).A.matrix (coord x)
  obtain ⟨I, hI⟩ := finite_cover (p := p) C.center
  refine ⟨⟨I, fun i => C.B i.val, ?_, fun i j => E i.val j.val,
    fun i _ hh => transition_identity D C hi E i.val hh,
    fun i j k _ => transition_cocycle D C hi E i.val j.val k.val,
    fun i => F i.val, ?_, ?_⟩⟩
  · intro x
    obtain ⟨i, hi, h⟩ := hI x
    exact ⟨⟨i, hi⟩, h⟩
  · intro i j x hx hy
    dsimp only [F]
    rw [mul_assoc, transition_cocycle D C hi E x i.val j.val (C.center x) hx hy]
  intro i x hx
  let a := coord x
  obtain ⟨q, hq⟩ := (C.B i.val).domain_principal
  have hdom : ∀ᶠ z in 𝓝 a, z ∈ (C.B i.val).domain :=
    ((analytic_eval q a).continuousAt.eventually_ne ((hq a).mp hx)).mono fun z h => (hq z).mpr h
  have he : (fun t => localFrame T x t * (E x i.val).A.matrix t) =ᶠ[𝓝 a]
      inMarking U (F i.val) x := by
    filter_upwards [hdom, (near_affine x _).mp (C.overlap_near x), coord_near x x]
      with z hdom hy hcoord
    let y := pointAt x z
    change coord y = z at hcoord
    change localFrame T x z * (E x i.val).A.matrix z = mark U x y y * F i.val y
    rw [← hcoord] at hdom ⊢
    have hc := transition_cocycle D C hi E x y i.val hy.2.2.self_of_nhds.mem (C.center y) hdom
    rw [← hc, ← mul_assoc, transition_near D C hi E hy, mul_assoc]
  filter_upwards [C.near x, hdom, he.eventually_nhds] with z hz ht he
  have ha := (E x i.val).A.matrix_analyticAt ((E x i.val).regular z hz.mem ht)
  exact (hz.mul ((E x i.val).works z hz.mem ht) ha ht).congr he

end
end ZilberPink.Coordinates.Descent

/-!
## Visibility for small monodromy

In dimension at most five the moving Lie algebra has dimension at
most three. Each simple ideal has dimension at least three, so it
must be the whole algebra and is therefore defined over the rationals.
-/

namespace ZilberPink.Coordinates.Descent
open Module Fuchsian LieAlgebra LieAlgebra.IsKilling
noncomputable section

private theorem three_le_rank (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsSemisimple ℂ L] [Nontrivial L] : 3 ≤ finrank ℂ L := by
  obtain ⟨x, hx⟩ := exists_isCartanSubalgebra_engel ℂ L
  let H := LieSubalgebra.engel ℂ x
  letI : H.IsCartanSubalgebra := hx
  obtain ⟨t, ht, hk, _⟩ := FrickeCartan.root_count (rootSystem H)
  rw [Subspace.dual_finrank_eq] at hk
  rw [Fintype.card_coe] at ht
  rw [FrickeCartan.dimension_eq_roots H, ht]
  have : 0 < finrank ℂ H := finrank_pos
  omega

theorem flatIdeal_small {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    (D : V.MonodromySplit A.smooth z)
    (h : V.monodromyDimension z ≤ 5 ∨ SpinSquare.Dimension.TernaryIdeals (A := A) D) :
    D.flatIdeal = ⊥ := by
  rcases h with hs | ht
  · have hd : finrank ℂ (D.movingLie ℂ) ≤ 3 := by
      rw [← (D.movingLieEquiv ℂ).finrank_eq, finrank_pi, Fintype.card_fin, D.rank_eq]
      have := V.monodromy_dimensions A.smooth z
      omega
    letI := D.isSemisimple_movingLie ℂ
    apply D.flatIdeal_eq_bot_of_rational_factors
    intro J hJ σ x _
    letI := IsSemisimple.isSimple_of_isAtom J hJ
    letI : Nontrivial J := (LieSubmodule.nontrivial_iff_ne_bot ℂ _ _).mpr hJ.ne_bot
    have he : J.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm J.toSubmodule.finrank_le (hd.trans (three_le_rank J)))
    change D.movingLieEquiv ℂ (σ ∘ x) ∈ J.toSubmodule
    rw [he]
    trivial
  exact ht.visible

end
end ZilberPink.Coordinates.Descent

/-!
## Arithmetic descent of the visible moving adjoint

These are coordinate presentations on finite Zariski covers.
Visibility is used to prove compatibility in the function field.
The local comparison and the arithmetic connection on the test
curve remain hypotheses in general.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal FlagJets FlagJets.Recenter Fuchsian
noncomputable section
variable {d r m : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {z : (obj p hp).X}
    (D : V.MonodromySplit (obj p hp).smooth z)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

theorem zariski_iff_comparison (hi : D.flatIdeal = ⊥) :
    Nonempty (ZariskiPresentation (hp := hp) U J) ↔ ComparesWith U J := by
  constructor
  · rintro ⟨T⟩
    exact T.compares
  intro h
  obtain ⟨T⟩ := (moving_comparison_iff_atlas D).mp h
  exact zariski_of_atlas D hi T

/-- One germ determines whether the filtered Lie connection has
an arithmetic presentation on a finite Zariski cover. -/
theorem zariski_iff_patch (hi : D.flatIdeal = ⊥) {x : (obj p hp).X}
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m) :
    Nonempty (ZariskiPresentation (hp := hp) U J) ↔
      ∃ H : (U).ArithmeticPatch L, H.i = x ∧ RegularBracket H J :=
  (zariski_iff_comparison D hi).trans (moving_comparison_iff_patch D L)

/-- No connection or comparison hypothesis is needed in these cases.
For the ternary ideals there is no bound on their number. -/
theorem zariski_of_small_ideals (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (h : V.monodromyDimension z ≤ 5 ∨ SpinSquare.Dimension.TernaryIdeals (A := obj p hp) D) :
    Nonempty (ZariskiPresentation (hp := hp) U J) := by
  obtain ⟨T⟩ := moving_atlas_of_small_ideals D ha h
  exact zariski_of_atlas D (flatIdeal_small (A := obj p hp) D h) T

/-- On one encoding arc only the unfiltered logarithmic connection is
tested. Its order can be chosen uniformly in the base dimension. -/
theorem zariski_iff_arc (R b : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), p.totalDegree ≤ b →
      ∀ (r : ℕ), r ≤ R → ∀ (V : Variation (obj p hp).M r) (z : (obj p hp).X)
      (D : V.MonodromySplit (obj p hp).smooth z), D.flatIdeal = ⊥ →
      ∀ x : (obj p hp).X, (∀ i, IsAlgebraic ℚ ((back p x).val i)) →
      (∀ t ∈ punctures x N, IsAlgebraic ℚ t) →
      (Nonempty (ZariskiPresentation (hp := hp) D.moving.variation (D.E.adjointMap ℂ)) ↔
        ArithmeticConnection (D.moving.variation.pullback (regular_arcMap x N))) := by
  obtain ⟨N, hN, h⟩ := moving_arc_criterion R b
  refine ⟨N, hN, fun d p hp hb r hr V z D hi x hx ha => ?_⟩
  exact (zariski_iff_comparison D hi).trans (((h d p hp hb r hr V z D x hx ha).2 hi).symm)

/-- Equivalently, test ordinary return traces for the conjugate
equations of any one logarithmic realization of the arc pullback.
Existence of such a complex realization is part of the conclusion. -/
theorem zariski_arc_traces (R b : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), p.totalDegree ≤ b →
      ∀ (r : ℕ), r ≤ R → ∀ (V : Variation (obj p hp).M r) (z : (obj p hp).X)
      (D : V.MonodromySplit (obj p hp).smooth z), D.flatIdeal = ⊥ →
      ∀ x : (obj p hp).X, (∀ i, IsAlgebraic ℚ ((back p x).val i)) →
      (∀ t ∈ punctures x N, IsAlgebraic ℚ t) →
      let W := D.moving.variation.pullback (regular_arcMap x N)
      let P := punctures x N
      (∃ A, Nonempty (Realization W A) ∧ LogarithmicEnds P A) ∧
        ∀ A, Realization W A → LogarithmicEnds P A →
          (Nonempty (ZariskiPresentation (hp := hp) D.moving.variation (D.E.adjointMap ℂ)) ↔
            ScottMotion.IntegralSpectra P A) := by
  obtain ⟨N, hN, h⟩ := zariski_iff_arc R b
  refine ⟨N, hN, fun d p hp hb r hr V z D hi x hx ha => ?_⟩
  intro W P
  obtain ⟨A, C, _, hA, _⟩ := W.exists_regular_realization
  refine ⟨⟨A, ⟨C⟩, hA⟩, fun A C hA => ?_⟩
  exact (h d p hp hb r hr V z D hi x hx ha).trans
    ((ScottMotion.arithmetic_iff_omissions ha (ScottMotion.defaultMark_algebraic P)).trans
      (ScottMotion.omitsDisks_iff_spectra C hA
        (EllipticMotion.analytic_conjugates (C.regular_of_logarithmicEnds hA))))

end
end ZilberPink.Coordinates.Descent

/-!
## Monodromy of sums of small variations

A simple ideal detected by a rational projection of rank at most
three is the Killing complement of the kernel. This proves rationality
even when the same simple ideal acts in several summands.
-/

namespace ZilberPink.Coordinates.Descent

open Matrix Module Filter Fuchsian SpinSquare.Dimension WeightedVariation
open private matrix_conjugate from ZilberPink.SpinDimensionConjugate
noncomputable section

variable {S : ModelObj} {r s : ℕ} {z : S.X} {V : Variation S.M r}

private def SmallMaps (V : Variation S.M r) (z : S.X) :=
  let H := lieSpace (V.rational_algebraicMonodromy z)
  ∀ X ∈ H, X ≠ 0 → ∃ (n : ℕ) (f : Mat r →ₗ[ℂ] Mat n), f X ≠ 0 ∧ finrank ℂ (H.map f) ≤ 3 ∧
    (∀ (σ : ℂ ≃+* ℂ) Y, f (Y.map σ) = (f Y).map σ) ∧
    ∀ A ∈ H, ∀ B ∈ H, f (A*B-B*A) = f A * f B - f B * f A

private theorem SmallMaps.ternary (h : SmallMaps (S := S) V z) (D : V.MonodromySplit S.smooth z) :
    TernaryIdeals (A := S) D := by
  intro I hI
  let L := D.movingLie ℂ
  letI := D.isSemisimple_movingLie ℂ
  letI := LieAlgebra.IsSemisimple.isSimple_of_isAtom I hI
  letI : Nontrivial I := (LieSubmodule.nontrivial_iff_ne_bot ℂ L L).mpr hI.ne_bot
  have hl (u : L) : u.val ∈ lieSpace (V.rational_algebraicMonodromy z) := by
    have hh : u.val ∈ D.movingLie ℂ := u.property
    rw [D.movingLie_complex] at hh
    exact hh
  obtain ⟨u, hu⟩ := exists_ne (0 : I)
  obtain ⟨n, f, hv, hm, hr, hb⟩ := h u.val.val (hl _) (fun he => hu (Subtype.ext (Subtype.ext he)))
  let g : L →ₗ[ℂ] Mat n := f.comp L.toSubmodule.subtype
  let K : LieIdeal ℂ L := {
    toSubmodule := g.ker
    lie_mem := by
      intro a b hk
      change f (a.val * b.val - b.val * a.val) = 0
      rw [hb _ (hl a) _ (hl b), show f b.val = 0 from hk, mul_zero, zero_mul, sub_self] }
  have hd : Disjoint I K := hI.not_le_iff_disjoint.mp (fun ht => hv (ht u.property))
  have hle : I.toSubmodule ≤ K.killingCompl.toSubmodule := by
    intro a ha
    exact K.mem_killingCompl.mpr (fun b hb => FrickeIdeal.killing_disjoint hd.symm hb ha)
  have he : finrank ℂ K.killingCompl.toSubmodule ≤ 3 := by
    have hlow : g.range ≤ (lieSpace (V.rational_algebraicMonodromy z)).map f := by
      rintro _ ⟨v, rfl⟩
      exact Submodule.mem_map_of_mem (hl v)
    have ht := (Submodule.finrank_mono hlow).trans hm
    have hj := g.finrank_range_add_finrank_ker
    have hk := Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr K.isCompl_killingCompl)
    change finrank ℂ g.ker + finrank ℂ K.killingCompl.toSubmodule = finrank ℂ L at hk
    omega
  have hmin : 3 ≤ finrank ℂ I.toSubmodule := three_le_rank I
  have eq : I = K.killingCompl := by
    rw [← LieSubmodule.toSubmodule_inj]
    exact Submodule.eq_of_le_of_finrank_le hle (he.trans hmin)
  constructor
  · rw [Variation.MonodromySplit.idealCoordinates, Submodule.comap_equiv_eq_map_symm,
      (D.movingLieEquiv ℂ).symm.finrank_map_eq]
    exact le_antisymm ((Submodule.finrank_mono hle).trans he) hmin
  rw [eq]
  apply compl_defined (A := S) D K
  intro σ v hv
  change f (D.E.asMatrix ℂ (σ ∘ v)) = 0
  rw [matrix_conjugate, hr, show f (D.E.asMatrix ℂ v) = 0 from hv]
  ext; exact map_zero σ

private theorem small_single (hd : V.monodromyDimension z ≤ 5) : SmallMaps (S := S) V z := by
  intro X _ hn
  refine ⟨_, LinearMap.id, hn, ?_, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  rw [Submodule.map_id]
  change V.monodromyDimension z ≤ 3
  have := V.monodromy_dimensions S.smooth z
  omega

open HodgeSum in
private theorem SmallMaps.add {W : Variation S.M s} (hw : V.weight = W.weight)
    (ha : SmallMaps (S := S) V z) (hb : SmallMaps (S := S) W z) :
    SmallMaps (S := S) (V.directSum W hw) z := by
  let U := V.directSum W hw
  let H := lieSpace (U.rational_algebraicMonodromy z)
  let L := projLeft r s
  let R := projRight r s
  have hg : H ≤ lieSpace (U.rational_genericGroup S.smooth z) := by
    rw [U.generic_lie_eq_monodromy_sup_centralizer z]
    exact le_sup_left
  have he (X : Mat (r+s)) (hX : X ∈ H) : X = block (L.l X) (R.l X) :=
    JointCentralizer.generic_blocks V W hw z X (hg hX)
  intro X hX hn
  suffices hh : ∃ (n : ℕ) (P : MTQuotient (r+s) n) (A : Variation S.M n),
      P.l X ≠ 0 ∧ H.map P.l = lieSpace (A.rational_algebraicMonodromy z) ∧
      (∀ T ∈ H, P.Respects T) ∧ SmallMaps (S := S) A z by
    obtain ⟨n, P, A, hn, hm, hu, hA⟩ := hh
    have hi (Y : Mat (r+s)) (hy : Y ∈ H) : P.l Y ∈ lieSpace (A.rational_algebraicMonodromy z) :=
      hm ▸ Submodule.mem_map_of_mem hy
    obtain ⟨m, f, h₁, h₂, h₃, h₄⟩ := hA _ (hi X hX) hn
    refine ⟨m, f.comp P.l, h₁, ?_, ?_, ?_⟩
    · change finrank ℂ (H.map (f.comp P.l)) ≤ 3
      rwa [Submodule.map_comp, hm]
    · intro σ Y
      simp only [LinearMap.comp_apply, P.l_map, h₃]
    intro C hC E hE
    rw [LinearMap.comp_apply, map_sub P.l, P.l_mul (hu C hC), P.l_mul (hu E hE)]
    exact h₄ _ (hi C hC) _ (hi E hE)
  obtain ⟨hL, hR⟩ := V.monodromy_projections W z hw
  by_cases hl : L.l X = 0
  · refine ⟨s, R, W, ?_, hR, ?_, hb⟩
    · intro hr
      exact hn (by rw [he X hX, hl, hr]; exact Transvection.block_zero)
    intro T ht
    change R.q*T = R.l T*R.q
    nth_rw 1 [he T ht]
    exact project_right ..
  refine ⟨r, L, V, hl, hL, ?_, ha⟩
  intro T ht
  change L.q*T = L.l T*L.q
  nth_rw 1 [he T ht]
  exact project_left ..

private theorem rank_two (hr : r ≤ 2) : V.monodromyDimension z ≤ 5 := by
  have ht := (lieSpace (V.rational_algebraicMonodromy z)).finrank_le
  change V.monodromyDimension z ≤ finrank ℂ (Mat r) at ht
  rw [show finrank ℂ (Mat r) = r*r by simp [Mat, finrank_matrix]] at ht
  exact ht.trans ((Nat.mul_le_mul hr hr).trans (by decide))

variable {w : ℤ}

/-- The small monodromy condition is tested before forming the sum. -/
theorem ternary_sum (L : List (WeightedVariation S.M w))
    (h : ∀ U ∈ L, U.V.monodromyDimension z ≤ 5)
    (D : (sum L).V.MonodromySplit S.smooth z) : TernaryIdeals (A := S) D := by
  apply SmallMaps.ternary _ D
  clear D
  induction L with
  | nil =>
    exact small_single (rank_two (S := S) (by change 0 ≤ 2; decide))
  | cons U L ih =>
    exact SmallMaps.add (U.weight.trans (sum L).weight.symm) (small_single (h U (by simp)))
      (ih fun T ht => h T (List.mem_cons_of_mem _ ht))

open AffinePrincipal in
/-- Arbitrarily many rank-two systems on one arithmetic principal
open are allowed. The monodromies need not be independent. -/
theorem zariski_of_rank_two_sum {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    (ha : PrimeChart.ArithmeticProjection.Algebraic p) (L : List (WeightedVariation (obj p hp).M w))
    (hr : ∀ U ∈ L, U.r ≤ 2) {x : (obj p hp).X}
    (D : (sum L).V.MonodromySplit (obj p hp).smooth x) :
    Nonempty (ZariskiPresentation (hp := hp) D.moving.variation (D.E.adjointMap ℂ)) :=
  zariski_of_small_ideals D ha (.inr (ternary_sum (S := obj p hp) L
    (fun U hU => rank_two (S := obj p hp) (hr U hU)) D))

set_option maxHeartbeats 1600000 in
open Legendre Legendre.PeriodSquare.AffineGraph AffinePrincipal MvPolynomial in
/-- The Legendre systems with parameters `t` and `t+1` give a six-dimensional
moving adjoint on the complement of the roots of `t*(t-1)*(t+1)`. -/
theorem exists_six_dimensional_presentation :
    ∃ (p : PrimeChart.Pol 1) (hp : p ≠ 0) (V : Variation (obj p hp).M 4)
      (x : (obj p hp).X) (D : V.MonodromySplit (obj p hp).smooth x),
      PrimeChart.ArithmeticProjection.Algebraic p ∧ V.monodromyDimension x = 6 ∧
      Nonempty (ZariskiPresentation (hp := hp) D.moving.variation (D.E.adjointMap ℂ)) := by
  let p : PrimeChart.Pol 1 := MvPolynomial.map (algebraMap ℚ ℂ) (X 0 * (X 0 - 1) * (X 0 + 1))
  have ha : PrimeChart.ArithmeticProjection.Algebraic p := by
    intro e
    simp only [p, MvPolynomial.coeff_map]
    exact isAlgebraic_algebraMap _
  have hp : p ≠ 0 := by
    intro he
    have ht := congrArg (eval (fun _ => (2 : ℂ))) he
    norm_num [p] at ht
  let P := poles 1 1
  have ht (v : Vec 1) : eval v p = 0 ↔ v 0 ∈ P := by
    simp [p, P, PeriodSquare.AffineGraph.poles, twice, Legendre.Parameter.mem_branches one_ne_zero, sub_eq_zero, or_assoc]
    tauto
  let A := obj p hp
  let B := ClosedFamily.plane P
  let f (x : part p) := AffineLine.of ((back p x).val 0) (mt (ht _).mpr (back p x).property)
  have hd : Function.Surjective f := by
    intro t
    let v : region p := ⟨fun _ => AffineLine.coord t, mt (ht _).mp (AffineLine.coord_notMem t)⟩
    exact ⟨into p v, AffineLine.coord_injective (by simp [f, v])⟩
  have hf : A.M.RegularInCharts B.M f := by
    change (model p).RegularInCharts (AffineLine.model P) f
    refine fun _ => ⟨Set.univ, 0, 0, X, fun _ => 1, isOpen_univ, Set.mem_univ _, fun u _ =>
      ⟨nonzero _ _, by simp, fun i => ?_⟩⟩
    simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, div_one, true_and, eval_X]
    rw [AffineLine.chart_zero]
    fin_cases i
    · exact (div_self (nonzero p u)).symm
    exact AffineLine.coord_of ..
  let W : Variation B.M 4 := system one_ne_zero 1
  let U := W.pullback hf
  let x := Classical.arbitrary A.X
  obtain ⟨D⟩ := U.exists_monodromySplit_smooth A.smooth x
  have he := W.pullback_monodromy_lie_of_dense (A := A) (B := B) hf hd.denseRange x
  have hw : SmallMaps (S := B) W (f x) :=
    SmallMaps.add (S := B) (V := (left (a := 1) 1).variation)
      (W := (right (a := 1) one_ne_zero 1).variation) rfl
      (small_single (rank_two le_rfl)) (small_single (rank_two le_rfl))
  have hu : SmallMaps (S := A) U x := by
    unfold SmallMaps U
    rw [he]
    exact hw
  refine ⟨p, hp, U, x, D, ha, ?_, zariski_of_small_ideals D ha (.inr (hu.ternary D))⟩
  exact (congrArg (fun M : Submodule ℂ (Mat 4) => finrank ℂ M) he).trans
    (ranks (a := 1) one_ne_zero 1 (by norm_num) (f x)).1

end
end ZilberPink.Coordinates.Descent
