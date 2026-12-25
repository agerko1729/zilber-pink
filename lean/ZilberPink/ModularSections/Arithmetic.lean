import ZilberPink.ModularSections.Dimension
import ZilberPink.GlobalCounts.Criterion
import ZilberPink.GlobalCounts.Modular

/-!
# Monodromy on full-dimensional weighted inputs

Fixing any d slots leaves only finitely many solutions. Thus every
projection to d slots is dominant on an input of dimension d. When
d is positive, the pullback from each individual slot is filling.
-/

namespace ZilberPink.Legendre.PowerSections
open Set Coordinates ModelObj AffineLine Factors TriangleCusp HeckeExcess DisjointCusp
noncomputable section

variable {k d : ℕ}

theorem Rule.projects (R : Rule k d) {Y : Subvariety (power k).X} (hd : sdim Y = d)
    (ht : ∀ x ∈ (Y : Set (power k).X), R.Fits (Invariants x)) (p : Fin d ↪ Fin k) :
    (projection_regular p).imageClosure Y = whole (power d).X := by
  let s : Schedule k d := ⟨p, fun _ => none, by simp⟩
  have h := (projection_regular p).dimension_of_finite_fiberIn Y (fun y => by
    refine (finite_preimage ((R.test s).finite_fixed (Invariants y) (fun _ => 0))).subset ?_
    intro x hx
    refine ⟨(ht x hx.1).test s, fun a => ?_⟩
    exact (congrFun (project_invariants p x) a).symm.trans (congrFun (congrArg Invariants hx.2) a))
  by_contra hn
  have hh := sdim_strictMono (power d).smooth.1 (lt_of_le_of_ne (le_whole _) hn)
  rw [h, hd, dimension_whole] at hh
  exact lt_irrefl _ hh

theorem Rule.moving (R : Rule k d) {B : ModelObj} {f : B.X → (power k).X}
    (hf : B.M.RegularInCharts (power k).M f) (hd : sdim (hf.imageClosure (whole B.X)) = d)
    (hp : 0 < d) (ht : ∀ x ∈ (hf.imageClosure (whole B.X) : Set (power k).X), R.Fits (Invariants x)) :
    ((joint k).V.pullback hf).OrbitFromMonodromy := by
  have hk : d ≤ k := by
    have hh := (sdim_strictMono (power k).smooth.1).monotone (le_whole (hf.imageClosure (whole B.X)))
    rw [hd, dimension_whole] at hh
    exact_mod_cast hh
  change (WeightedVariation.pullback hf (WeightedVariation.sum (origin.slotList line standard k))).V.OrbitFromMonodromy
  rw [WeightedVariation.pullback_sum]
  apply WeightedVariation.sum_orbitFromMonodromy
  intro U hU
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hU
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hW
  let a : Fin d := ⟨0, hp⟩
  let e := Fin.castLEEmb hk
  let p := e.trans (Equiv.swap (e a) i).toEmbedding
  have hi : p a = i := Equiv.swap_apply_left (e a) i
  let g := origin.slot_regular line k i
  let Y := hf.imageClosure (whole B.X)
  have hfull : g.imageClosure Y = whole line.X := by
    let T := g.imageClosure Y
    have hh : ((projection_regular p).imageClosure Y : Set (power d).X) ⊆ origin.slot line d a ⁻¹' (T : Set line.X) := by
      apply closure_minimal _ (T.isClosed.preimage (origin.slot_regular line d a).continuous)
      rintro _ ⟨x, hx, rfl⟩
      have he : origin.slot line d a (projection p x) = origin.slot line k (p a) x :=
        coord_injective (congrFun (projection_values p x) a)
      exact subset_closure ⟨x, hx, by rw [he, hi]⟩
    rw [R.projects hd ht p] at hh
    refine le_antisymm (le_whole _) (fun y _ => ?_)
    let z := line.powerMap origin line (fun _ => Classical.arbitrary origin.X) (fun _ : Fin d => id) y
    have hz : origin.slot line d a z = y := line.slot_powerMap origin line _ _ a y
    exact hz ▸ (show origin.slot line d a z ∈ (T : Set line.X) from hh (mem_univ z))
  let V := standard.V.pullback g
  change (V.pullback hf).OrbitFromMonodromy
  apply (V.pullback hf).orbitFromMonodromy_of_filling
  rw [(V.pullback_ranks hf (power k).smooth _).2, V.pullback_period hf (power k).smooth _]
  change (standard.V.pullback g).data.a Y ≤ (standard.V.pullback g).data.p Y
  rw [(standard.V.pullback_ranks g line.smooth _).2, standard.V.pullback_period g line.smooth _, hfull]
  exact usual_domain.trans_le usual_period.ge

end
end ZilberPink.Legendre.PowerSections

/-!
## Arithmetic estimates for systems on separated power sections

On a smooth presentation with finite fibers, any local Hodge
representation having full period rank on every member inherits
the two arithmetic estimates. This includes the moving adjoint.
-/

namespace ZilberPink.Legendre.PowerSections.Rule
open Set Coordinates ModelObj Factors TriangleCusp HeckeExcess RankSections ConjugateCount RationalAdvance
open private ConjugateCount.singleton_inj from ZilberPink.GlobalCounts.Criterion
noncomputable section

variable {k d r : ℕ} {B : ModelObj}
local notation "E" => whole B.X

private theorem estimates (V : Variation B.M r) (hd : 0 < sdim E)
    (hp : ∀ Z, V.data.p Z = sdim Z) (h : (locus (excessive V E)).Finite) :
    (optima V.data.e (inside (E : Set B.X))).Finite ∧
    (optima V.data.δ (inside (E : Set B.X))).Finite ∧ ConjugateDrop V E ∧ DegreeEstimate V E := by
  have hi : (inside (locus (excessive V E))).Finite := h.powerset.preimage SetLike.coe_injective.injOn
  have ho : (optima V.data.e (inside (E : Set B.X))).Finite := by
    refine ((finite_singleton E).union hi).subset fun Z hZ => ?_
    rcases (le_whole Z).eq_or_lt with he | hl
    · exact .inl he
    exact .inr fun _ hx => mem_iUnion₂.mpr ⟨Z, ⟨le_whole _, hZ.2 E Subset.rfl hl⟩, hx⟩
  have he : V.data.δ = V.data.e := by
    funext Z
    change V.data.a Z - V.data.p Z = V.data.a Z - sdim Z
    rw [hp]
  have hf : (optimalPoints V E).Finite := ho.preimage ConjugateCount.singleton_inj.injOn
  obtain ⟨S, hS⟩ := B.parameters_closed hf.isClosed
  obtain ⟨N, hN⟩ := (hf.image fun x => lieDenominator V (point x)).bddAbove
  refine ⟨ho, by rwa [he], ⟨S, fun σ hσ s hs x hx _ => ?_⟩, fun _ => ⟨N, 0, fun x hx _ _ _ => ?_⟩⟩
  · have hy : s x ∈ optimalPoints V E := (hS σ hσ s hs).le (mem_image_of_mem _ hx)
    exact hy.2 E Subset.rfl (lt_of_le_of_ne hy.1 (ne_of_apply_ne sdim ((B.point_dim _).trans_lt hd).ne))
  simpa only [pow_zero, mul_one] using hN (mem_image_of_mem _ hx)

variable (R : Rule k d) {f : B.X → (power k).X} (hf : B.M.RegularInCharts (power k).M f)

theorem arithmetic (hd : sdim (hf.imageClosure E) = d) (hd' : 0 < d)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (ht : ∀ x ∈ (hf.imageClosure E : Set (power k).X), R.Fits (Invariants x))
    (V : Variation B.M r) (hv : ((joint k).V.pullback hf).LocalHodgeRepresentation V)
    (hp : ∀ Z, V.data.p Z = sdim Z) :
    (locus (excessive V E)).Finite ∧ (optima V.data.e (inside (E : Set B.X))).Finite ∧
      (optima V.data.δ (inside (E : Set B.X))).Finite ∧ ConjugateDrop V E ∧ DegreeEstimate V E := by
  have hdB : 0 < sdim E := by rw [←hf.sdim_imageClosure_of_finite_fibers hfin, hd]; exact Nat.cast_pos.mpr hd'
  have hu (Z : Subvariety B.X) :
      ((joint k).V.pullback hf).data.e Z = (joint k).V.data.e (hf.imageClosure Z) := by
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim,
      ((joint k).V.pullback_ranks hf (power k).smooth Z).2, hf.sdim_imageClosure_of_finite_fibers hfin]
  have h : (locus (excessive V E)).Finite := by
    refine ((R.finite_drops hd ht).biUnion (fun y _ => hfin y)).subset ?_
    intro x hx
    obtain ⟨Z, ⟨hz, he⟩, hx⟩ := mem_iUnion₂.mp hx
    have hl : (joint k).V.data.e (hf.imageClosure Z) < (joint k).V.data.e (hf.imageClosure E) := by
      rw [←hu, ←hu]
      have hh := hv.increment B.smooth hz
      simp only [Variation.source_defect_sdim] at he ⊢
      omega
    exact mem_iUnion₂.mpr ⟨f x, mem_iUnion₂.mpr ⟨hf.imageClosure Z,
      ⟨closure_mono (image_mono hz), hl⟩, subset_closure ⟨x, hx, rfl⟩⟩, rfl⟩
  exact ⟨h, estimates V hdB hp h⟩

theorem moving_arithmetic (hd : sdim (hf.imageClosure E) = d) (hd' : 0 < d) (hk : d < k)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (ht : ∀ x ∈ (hf.imageClosure E : Set (power k).X), R.Fits (Invariants x))
    {z : B.X} (D : ((joint k).V.pullback hf).MonodromySplit B.smooth z) :
    let W := D.moving.weighted
    ArithmeticSamples.Moving W z ∧ (locus (excessive W.V E)).Finite ∧
      (optima W.V.data.e (inside (E : Set B.X))).Finite ∧
      (optima W.V.data.δ (inside (E : Set B.X))).Finite ∧ ConjugateDrop W.V E ∧ DegreeEstimate W.V E := by
  have hb := (hf.sdim_imageClosure_of_finite_fibers hfin E).symm.trans hd
  let V := (joint k).V.pullback hf
  have ha : D.moving.variation.data.a E = k := by
    rw [D.orbitFromMonodromy_iff.mp (R.moving hf hd hd' ht),
      ((joint k).V.pullback_ranks hf (power k).smooth _).2, R.full hd hd' ht]
  have hr : 4 ≤ D.s := by
    by_contra! hn
    have := D.moving.variation.domain_le_one_low_rank (by omega) E
    omega
  have hp (Z : Subvariety B.X) : D.moving.variation.data.p Z = sdim Z := by
    rw [D.moving_period, (joint k).V.pullback_period hf (power k).smooth, Orbit.period_dimension,
      hf.sdim_imageClosure_of_finite_fibers hfin]
  have hm : ArithmeticSamples.Moving (B := B) D.moving.weighted z :=
    ⟨D.fullLie, D.moving_rank_at, D.noMonodromyInvariants, hr, by omega,
      show sdim E < D.moving.variation.data.a E by omega, hp⟩
  exact ⟨hm, R.arithmetic hf hd hd' hfin ht D.moving.variation (V.endSubsystem_representation B.smooth z D.moving) hp⟩

end
end ZilberPink.Legendre.PowerSections.Rule

/-!
## Lie projector denominators on weighted modular loci

At orbit rank at most k − d, the exponents and the pivot relations
give a polynomial bound in the joint degree of the Legendre parameters.
This includes the equality case and requires no optimality assumption.
-/

namespace ZilberPink.Legendre.PowerSections
open Set Coordinates RationalAdvance TriangleCusp AffineLine HeckeExcess ConjugateCount
open private Orbit.index_of_polynomial_height Orbit.degree_control Orbit.full_presentation
  from ZilberPink.GlobalCounts.Modular
open private HeckeExcess.coord_degree from ZilberPink.ModularOrbits.Counting
noncomputable section

variable {k d : ℕ}

private theorem linear_denominator (k : ℕ) (C : ℝ) :
    ∃ A n : ℕ, ∀ x : (power k).X, (∀ i, IsAlgebraic ℚ (parameters x i)) →
      coordinateHeights (Invariants x) (C * coordinateDegree (parameters x)) →
      lieDenominator (joint k).V (point x) ≤ A * coordinateDegree (parameters x) ^ n := by
  obtain ⟨A, e, hA⟩ := Orbit.index_of_polynomial_height C 1
  obtain ⟨B, hB, h⟩ := Orbit.degree_control A e
  let P := Orbit.full_presentation k
  obtain ⟨m, hm⟩ := P.intrinsicHeight
  obtain ⟨c, hc⟩ := lieDenominator_le_intrinsicHeight (joint k).V
  let t := m * (9 * ((joint k).r * (joint k).r))
  refine ⟨c * B ^ t, max 4 e * t, fun x ha hh => ?_⟩
  have hx := hA (parameters x) (P.1 x) ha (fun i _ => by rw [pow_one]; exact (hh i).2)
  obtain ⟨_, hu⟩ := exists_coordinateHeights ha
  have hpos : 2 ≤ B * coordinateDegree (parameters x) ^ (max 4 e) :=
    hB.trans (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hu.degree_pos))
  have hi := hm (mem_singleton x) (CM.maximal_at_singleton (joint k).V x) hpos (h _ (P.1 x) hx)
  rw [mul_assoc, pow_mul (coordinateDegree (parameters x)), ← mul_pow, pow_mul]
  exact (hc (point x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))

theorem Recurrence.denominator (R : Recurrence k d) :
    ∃ A n : ℕ, ∀ x : (power k).X, R.Fits (Invariants x) → R.Flex (Invariants x) →
      (∀ i, IsAlgebraic ℚ (parameters x i)) ∧
        lieDenominator (joint k).V (point x) ≤ A * coordinateDegree (parameters x) ^ n := by
  obtain ⟨C, hC, h⟩ := R.flex_height 1 zero_lt_one
  obtain ⟨A, n, hn⟩ := linear_denominator k (2 * C)
  refine ⟨A, n, fun x hf hu => ?_⟩
  have hj := R.flex_algebraic hf hu
  have ha (i : Fin k) : IsAlgebraic ℚ (parameters x i) :=
    ModularDescent.algebraic_preimage (coord_notMem _) (fun σ => σ.fix (hj i))
  have hd : Orbit.maxDegree (Invariants x) ≤ coordinateDegree (parameters x) :=
    Finset.sup_le (fun i _ => (HeckeExcess.coord_degree hj i).trans (IsogenyHeight.invariant_tuple_degree ha))
  obtain ⟨_, ht⟩ := exists_coordinateHeights ha
  have hb : 1 + (Orbit.maxDegree (Invariants x) : ℝ) ≤ 2 * coordinateDegree (parameters x) := by
    rw [two_mul]
    exact add_le_add (Nat.one_le_cast.mpr ht.degree_pos) (Nat.cast_le.mpr hd)
  have hh := h _ hf hu hj
  rw [Real.rpow_one] at hh
  refine ⟨ha, hn x ha (fun i => ⟨hj i, (hh i).2.mono ?_⟩)⟩
  rw [mul_comm 2 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hC

theorem Rule.denominator (R : Rule k d) (hd : d ≤ k) :
    ∃ A n : ℕ, ∀ x : (power k).X, R.Fits (Invariants x) → (joint k).V.pointOrbitRank x ≤ (k : ℤ) - d →
      (∀ i, IsAlgebraic ℚ (parameters x i)) ∧
        lieDenominator (joint k).V (point x) ≤ A * coordinateDegree (parameters x) ^ n := by
  choose a e h using fun s => (R.test s).denominator
  obtain ⟨A, hA⟩ := Finite.exists_le a
  obtain ⟨n, hn⟩ := Finite.exists_le e
  refine ⟨A, n, fun x hf hr => ?_⟩
  obtain ⟨s, hs⟩ := R.exists_test hd x hr
  obtain ⟨ha, hh⟩ := h s x (hf.test s) hs
  obtain ⟨_, ht⟩ := exists_coordinateHeights ha
  exact ⟨ha, hh.trans (Nat.mul_le_mul (hA s) (Nat.pow_le_pow_right ht.degree_pos (hn s)))⟩

end
end ZilberPink.Legendre.PowerSections

/-!
## Relative field degrees of algebraic Legendre parameters

The finitely generated comparison field may contain transcendental
elements. After fixing the coefficients of a regular presentation,
distinct conjugates of the parameter tuple require distinct conjugates
of the source chart.
-/

namespace ZilberPink.Legendre.PowerSections
open Set Coordinates ModelObj Factors TriangleCusp HeckeExcess AffineLine ConjugateCount RationalAdvance
open private ConjugateCount.agrees from ZilberPink.GlobalCounts.Galois
noncomputable section

variable {B : ModelObj} {k d : ℕ} {f : B.X → (power k).X}

theorem parameter_degree (hf : B.M.RegularInCharts (power k).M f) (S : Finset ℂ) :
    ∃ C : ℕ, ∀ x : B.X, (∀ i, IsAlgebraic ℚ (parameters (f x) i)) →
      ∀ j, B.M.rep x j ≠ 0 → 0 < relDegree S (B.M.chart j x) →
        coordinateDegree (parameters (f x)) ≤ C * relDegree S (B.M.chart j x) := by
  classical
  obtain ⟨R, hR⟩ := B.parameters_action
  obtain ⟨U, hU⟩ := line.parameters_action
  choose F hF using fun i => B.parameters_map line ((origin.slot_regular line k i).comp hf)
  obtain ⟨δ, hδ, hb⟩ := bounded_tuples (S ∪ R ∪ U ∪ Finset.univ.biUnion F)
  obtain ⟨C, hC⟩ := exists_nat_ge δ⁻¹
  refine ⟨C, fun x hx j hj hd => ?_⟩
  let K := IntermediateField.adjoin ℚ (S : Set ℂ)
  let v := B.M.chart j x
  let L := IntermediateField.adjoin K (range v)
  letI : FiniteDimensional K L := Module.finite_of_finrank_pos hd
  have ha (i) : IsAlgebraic K (v i) :=
    IsAlgebraic.algHom L.val (Algebra.IsAlgebraic.isAlgebraic
      (⟨v i, IntermediateField.subset_adjoin K _ (mem_range_self _)⟩ : L))
  let P := {y : B.X | B.M.rep y j ≠ 0 ∧ B.M.chart j y ∈ relativeOrbit K v}
  have hi : InjOn (B.M.chart j) P := fun _ hy _ hz => B.M.eq_of_chart_eq hy.1 hz.1
  have hu : B.M.chart j '' P ⊆ relativeOrbit K v := by rintro _ ⟨_, hy, rfl⟩; exact hy.2
  have hp := (finite_relativeOrbit ha).subset hu
  obtain ⟨_, hH⟩ := exists_coordinateHeights hx
  obtain ⟨E, hE, he⟩ := hb hH
  have hu' : (E : Set _) ⊆ (parameters ∘ f) '' P := by
    intro w hw
    obtain ⟨_, σ, hs, rfl⟩ := he w hw
    obtain ⟨s, hsa⟩ := hR σ (fun c hc => hs c (by simp [hc]))
    obtain ⟨t, hta⟩ := hU σ (fun c hc => hs c (by simp [hc]))
    have hK : EqOn σ (RingEquiv.refl ℂ) K :=
      ConjugateCount.agrees (fun c => σ.toRingHom.toRatAlgHom.commutes c)
        (fun c hc => hs c (by simp [show c ∈ S from hc]))
    refine ⟨s x, ⟨?_, σ, hK, hsa.chart j x⟩, funext fun i => ?_⟩
    · obtain ⟨c, hc, hc'⟩ := hsa.rep x
      rw [hc']
      exact mul_ne_zero hc (by simpa using hj)
    have ht := hF i σ (fun c hc => hs c (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩))) s t hsa hta x
    change coord ((origin.slot line k i ∘ f) (s x)) = σ (coord (origin.slot line k i (f x)))
    rw [ht]
    have hh := congrFun (hta.chart (0 : Fin 2) (origin.slot line k i (f x))) (1 : Fin 2)
    simpa [ProjectiveModel.chart, line] using hh.symm
  have hP := hp.of_finite_image hi
  have hn := (ncard_le_ncard hu' (hP.image _)).trans (ncard_image_le hP)
  have ht := ncard_le_ncard hu (finite_relativeOrbit ha)
  rw [hi.ncard_image, ncard_relativeOrbit ha] at ht
  rw [ncard_coe_finset] at hn
  have hr : (coordinateDegree (parameters (f x)) : ℝ) ≤ δ⁻¹ * relDegree S v :=
    (le_inv_mul_iff₀ hδ).mpr (hE.trans (Nat.cast_le.mpr (hn.trans ht)))
  exact_mod_cast hr.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))

theorem Rule.relative_denominator (R : Rule k d) (hd : d ≤ k)
    (hf : B.M.RegularInCharts (power k).M f) (S : Finset ℂ) :
    ∃ A n : ℕ, ∀ x : B.X, R.Fits (Invariants (f x)) →
      (joint k).V.pointOrbitRank (f x) ≤ (k:ℤ) - d →
      ∀ j, B.M.rep x j ≠ 0 → 0 < relDegree S (B.M.chart j x) →
        lieDenominator ((joint k).V.pullback hf) (point x) ≤ A * relDegree S (B.M.chart j x)^n := by
  obtain ⟨A, n, h⟩ := R.denominator hd
  obtain ⟨C, hC⟩ := parameter_degree hf S
  refine ⟨A*C^n, n, fun x hx hr j hj hp => ?_⟩
  obtain ⟨ha, he⟩ := h (f x) hx hr
  have ht := hC x ha j hj hp
  rw [mul_assoc, ←mul_pow]
  refine le_trans ?_ (he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht n)))
  obtain ⟨_, rfl, _, P, b, hb, hi, hn⟩ := lieDenominator_spec (joint k).V (point (f x))
  exact lieDenominator_le _ ⟨x, rfl, CM.maximal_at_singleton _ x, P, b, hb, hi, hn⟩

end
end ZilberPink.Legendre.PowerSections

/-!
## Density at the expected orbit rank

Prescribing CM in any d distinct slots gives a dense subset by
dominance. Removing the finite locus of strict drops leaves points
with orbit rank exactly k − d.
-/

namespace ZilberPink.Legendre.PowerSections.Rule
open Set Coordinates ModelObj Factors TriangleCusp HeckeExcess DisjointCusp RankSections ConjugateCount
noncomputable section

variable {k d : ℕ} (R : Rule k d) {Y : Subvariety (power k).X}

theorem isolated_projection (hf : ∀ x ∈ (Y : Set (power k).X), R.Fits (Invariants x))
    (p : Fin d ↪ Fin k) {x : (power k).X} (hx : x ∈ (Y : Set (power k).X)) :
    IsolatedFiber (fun y => Invariants y ∘ p) Y x := by
  let s : Schedule k d := ⟨p, fun _ => none, by simp⟩
  let A := (Y : Set (power k).X) ∩ (fun y => Invariants y ∘ p) ⁻¹' {Invariants x ∘ p}
  have hA : A.Finite :=
    (finite_preimage ((R.test s).finite_fixed (Invariants x ∘ p) (fun _ => 0))).subset
      (fun y hy => ⟨(hf y hy.1).test s, fun i => congrFun hy.2 i⟩)
  letI : Finite A := hA.to_subtype
  refine ⟨singleton_subset_iff.mpr ⟨hx, rfl⟩, fun W hW hlt => ?_⟩
  obtain ⟨b, hb⟩ := Cover.one_member W.isIrreducible (fun y : A => {y.val})
    (fun _ => isClosed_singleton) (fun y hy => ⟨⟨y, hW hy⟩, rfl⟩)
  have he : x = b.val := hb (hlt.le rfl)
  exact hlt.not_ge (fun _ hy => (hb hy).trans he.symm)

private theorem rank_cm (p : Fin d ↪ Fin k) (x : (power k).X)
    (h : ∀ i, parameters x (p i) ∈ exceptional) : (joint k).V.pointOrbitRank x ≤ (k : ℤ) - d := by
  have ht : {i | parameters x i ∉ exceptional} ⊆ (range p)ᶜ := by
    rintro _ hi ⟨a, rfl⟩
    exact hi (h a)
  have hr : (parameterClasses (parameters x)).ncard ≤ (range p)ᶜ.ncard :=
    (ncard_image_le (toFinite _)).trans (ncard_le_ncard ht (toFinite _))
  have hd := ncard_add_ncard_compl (range p)
  rw [ncard_range_of_injective p.injective, Nat.card_fin, Nat.card_fin] at hd
  rw [rank_ordinary]
  change ((parameterClasses (parameters x)).ncard : ℤ) ≤ (k : ℤ) - d
  omega

theorem dense_equality (hd : sdim Y = d) (hp : 0 < d)
    (hf : ∀ x ∈ (Y : Set (power k).X), R.Fits (Invariants x)) (p : Fin d ↪ Fin k) :
    closure {x ∈ (Y : Set (power k).X) | (∀ i, parameters x (p i) ∈ exceptional) ∧
      (joint k).V.pointOrbitRank x = (k : ℤ) - d} = (Y : Set (power k).X) := by
  let T := {x ∈ (Y : Set (power k).X) | (∀ i, parameters x (p i) ∈ exceptional) ∧
    (joint k).V.pointOrbitRank x = (k : ℤ) - d}
  let S := locus (excessive (B := power k) (joint k).V Y)
  have hs : S.Finite := R.finite_drops hd hf
  let H := {z : (power d).X | ∀ i, parameters z i ∈ exceptional}
  have hh : Dense H := origin.dense_slots line dense_CM_parameters d
  have hu : (Y : Set (power k).X) ⊆ closure T ∪ S := by
    apply (projection_regular p).subset_closed_of_dense_image Y (H := H)
      (by rw [R.projects hd hf p]; exact subset_univ _) (fun z _ => hh z) (isClosed_closure.union hs.isClosed)
    rintro x ⟨hx, hc⟩
    have hm (i : Fin d) : parameters x (p i) ∈ exceptional :=
      (show parameters (projection p x) i = parameters x (p i) from congrFun (projection_values p x) i) ▸ hc i
    rcases (rank_cm p x hm).eq_or_lt with he | hl
    · exact .inl (subset_closure ⟨hx, hm, he⟩)
    refine .inr (mem_iUnion₂.mpr ⟨point x, ⟨singleton_subset_iff.mpr hx, ?_⟩, rfl⟩)
    rw [Variation.source_defect_point, Variation.source_defect_sdim, R.full hd hp hf, hd]
    exact hl
  refine Subset.antisymm (closure_minimal (fun _ hx => hx.1) Y.isClosed) ?_
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _ isClosed_closure hs.isClosed hu with ht | ht
  · exact ht
  letI : Finite S := hs.to_subtype
  obtain ⟨x, hx⟩ := Cover.one_member Y.isIrreducible (fun x : S => {x.val})
    (fun _ => isClosed_singleton) (fun y hy => ⟨⟨y, ht hy⟩, rfl⟩)
  have := (sdim_strictMono (power k).smooth.1).monotone (show Y ≤ point x.val from hx)
  rw [hd, (power k).point_dim] at this
  omega

end
end ZilberPink.Legendre.PowerSections.Rule
