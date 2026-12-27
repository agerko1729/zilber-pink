import ZilberPink.MovingPeriods.Frozen
import ZilberPink.HodgeHeight.ExactRank
import ZilberPink.TransvectionBlock

/-!
# Denominator bounds when the orbit ranks add

The two point Lie spaces supply a block-diagonal Lie space containing
the joint grading. Its orthogonal projector acts separately on the
diagonal blocks and admits the product of the two clearing integers.
If the orbit ranks add, this is an exact-rank certificate even when
the joint point Lie algebra is strictly smaller than the block sum.
-/

namespace ZilberPink.Coordinates.AdditiveCost

open Matrix Set EndHodge GradingProjector PairGain HodgeSum RationalAdvance Dominant
open private left_entry left_trace trace_projection from ZilberPink.MovingPeriods.Frozen
open private integral_matrix integral_act ints from ZilberPink.MovingPeriods.Projectors
open private adjoint_in_lie from ZilberPink.DriftLieProjection
noncomputable section

variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) (x : B.X)

local notation "L" => MTQuotient.l (projLeft U.r V.r)
local notation "R" => MTQuotient.l (projRight U.r V.r)
local notation "J" => Variation.directSum U.V V.V (U.weight.trans V.weight.symm)

def axes : Submodule ℂ (Mat (U.r + V.r)) :=
  ((U.V.pointLieSpace x).prod (V.V.pointLieSpace x)).map (Transvection.blocks U.r V.r)

private theorem block_mem {A : Mat U.r} {D : Mat V.r}
    (ha : A ∈ U.V.pointLieSpace x) (hd : D ∈ V.V.pointLieSpace x) : block A D ∈ axes U V x :=
  ⟨(A, D), ⟨ha, hd⟩, rfl⟩

theorem rational : RationalSpace (axes U V x) := by
  rintro σ _ ⟨⟨A, D⟩, ⟨ha, hd⟩, rfl⟩
  change (block A D).map σ.toRingHom ∈ _
  rw [block_map]
  exact block_mem U V x ((U.V.markedGroup_rational (U.V.covers x)).map_mem_lie σ ha)
    ((V.V.markedGroup_rational (V.V.covers x)).map_mem_lie σ hd)

theorem closed : GradingLie.Closed (axes U V x) := by
  rintro _ ⟨⟨A, D⟩, ⟨ha, hd⟩, rfl⟩ _ ⟨⟨C, E⟩, ⟨hc, he⟩, rfl⟩
  change block A D * block C E - block C E * block A D ∈ _
  rw [block_mul, block_mul, block_sub]
  exact block_mem U V x ((U.V.markedGroup_rational (U.V.covers x)).commutator_mem_lie ha hc)
    ((V.V.markedGroup_rational (V.V.covers x)).commutator_mem_lie hd he)

theorem joint_le : (J).pointLieSpace x ≤ axes U V x := by
  intro X hX
  have he : X = block (L X) (R X) := U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x hX
  rw [he] at hX ⊢
  exact block_mem U V x (project_first U V x hX) (project_second U V x hX)

theorem grading_mem : GradingLie.fiber (J) x ∈ axes U V x :=
  joint_le U V x (grade_mem_lie _ _ _ ((J).polarized x x ((J).covers x)).basis)

private theorem rank_le : Filtered.rank (parabolicSpace (J).label ((J).H x x)) (axes U V x) ≤
    U.V.pointOrbitRank x + V.V.pointOrbitRank x := by
  have hb : JointCentralizer.Blocks (axes U V x) := by
    rintro _ ⟨⟨A, D⟩, _, rfl⟩
    change block A D = block (L (block A D)) (R (block A D))
    rw [(projLeft _ _).l_eq (project_left _ _), (projRight _ _).l_eq (project_right _ _)]
  have hL : (axes U V x).map L ≤ U.V.pointLieSpace x := by
    rintro _ ⟨_, ⟨⟨A, D⟩, ⟨ha, _⟩, rfl⟩, rfl⟩
    change L (block A D) ∈ _
    rwa [(projLeft _ _).l_eq (project_left _ _)]
  have hR : (axes U V x).map R ≤ V.V.pointLieSpace x := by
    rintro _ ⟨_, ⟨⟨A, D⟩, ⟨_, hd⟩, rfl⟩, rfl⟩
    change R (block A D) ∈ _
    rwa [(projRight _ _).l_eq (project_right _ _)]
  exact (JointCentralizer.block_rank_bounds U.V V.V (U.weight.trans V.weight.symm) x hb).2.trans
    (add_le_add (Filtered.rank_mono _ hL) (Filtered.rank_mono _ hR))

private theorem stable_adjoint {T : Mat (U.r + V.r)} (ht : T ∈ axes U V x) :
    ∃ Y ∈ axes U V x, ((J).Q x).map (algebraMap ℚ ℂ) * Y = T.transpose * ((J).Q x).map (algebraMap ℚ ℂ) := by
  obtain ⟨⟨A, D⟩, ⟨ha, hd⟩, rfl⟩ := ht
  obtain ⟨Y, hy, he⟩ := adjoint_in_lie (U.V.polarized x x (U.V.covers x)) ha
  obtain ⟨Z, hz, hf⟩ := adjoint_in_lie (V.V.polarized x x (V.V.covers x)) hd
  refine ⟨block Y Z, block_mem U V x hy hz, ?_⟩
  change (block _ _).map (algebraMap ℚ ℂ) * block Y Z = (block A D).transpose * (block _ _).map (algebraMap ℚ ℂ)
  rw [block_map, Transvection.transpose_blocks, block_mul, block_mul, he, hf]

theorem adjoint_trace {r : ℕ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {F : Mat r} {S : Submodule ℂ (Mat r)} (h : Polarized w a Q F)
    (P : Projector (form Q) (subspace S)) (X T : Mat r)
    (ha : ∃ Y ∈ S, Q.map (algebraMap ℚ ℂ) * Y = T.transpose * Q.map (algebraMap ℚ ℂ)) :
    (act P X * T).trace = (X * T).trace := by
  obtain ⟨Y, hy, he⟩ := ha
  let K := (form Q).map (algebraMap ℚ ℂ)
  have hh : K.mulVec (pack Y) = pack T.transpose := by
    rw [show K = action (Q.map (algebraMap ℚ ℂ)) from form_map h.nondegenerate]
    apply (unpackEquiv _).injective
    change unpack ((pair _ _).mulVec (pack Y)) = unpack (pack T.transpose)
    rw [unpack_mulVec, unpack_pack, unpack_pack, he, mul_assoc, mul_nonsing_inv _ h.form_unit, mul_one]
  have hp : K * P.val = P.val.transpose * K := P.adj
  have hy' : P.val.mulVec (pack Y) = pack Y := P.fixes _ (by rwa [mem_subspace, unpack_pack])
  rw [← pack_trace, ← pack_trace, act, pack_unpack, ← hh, ← vecMul_transpose, ← dotProduct_mulVec,
    mulVec_mulVec, ← hp, ← mulVec_mulVec, hy']

theorem projector (P : Projector (form ((J).Q x)) (subspace (axes U V x))) (X : Mat (U.r + V.r)) :
    act P X = block (act (U.V.gradingProjector x) (L X)) (act (V.V.gradingProjector x) (R X)) := by
  have ht {T : Mat (U.r + V.r)} (hT : T ∈ axes U V x) : (act P X * T).trace = (X * T).trace :=
    adjoint_trace ((J).polarized x x ((J).covers x)) P X T (stable_adjoint U V x hT)
  obtain ⟨⟨A, D⟩, ⟨ha, hd⟩, he⟩ := act_mem P X
  change block A D = act P X at he
  refine he.symm.trans (congrArg₂ block ?_ ?_)
  · apply trace_projection U.V x _ _ ha
    intro T hT
    have h := ht (block_mem U V x hT (V.V.pointLieSpace x).zero_mem)
    rw [← he, left_trace, left_trace, (projLeft _ _).l_eq (project_left _ _)] at h
    exact h
  apply trace_projection V.V x _ _ hd
  intro T hT
  have h := ht (block_mem U V x (U.V.pointLieSpace x).zero_mem hT)
  rw [← he, right_trace, right_trace, (projRight _ _).l_eq (project_right _ _)] at h
  exact h

/-- This clears the projector on the two axes even when the two
systems have common moving directions. -/
theorem clears_axes (P : Projector (form ((J).Q x)) (subspace (axes U V x))) :
    ∃ d : ℤ, d ≠ 0 ∧
      d.natAbs ≤ lieDenominator (B := B) U.V (point x) * lieDenominator (B := B) V.V (point x) ∧
      FixedSpan.Integral ((d : ℂ) • P.val) := by
  obtain ⟨d, hd, hi, he⟩ := (point_least U.V x (U.V.gradingProjector x)).1
  obtain ⟨b, hb, hk, hf⟩ := (point_least V.V x (V.V.gradingProjector x)).1
  refine ⟨d * b, mul_ne_zero hd hb, by rw [Int.natAbs_mul, he, hf],
    integral_matrix fun X hX => ?_⟩
  have hl : FixedSpan.Integral (L X) := by intro i j; rw [left_entry]; exact hX _ _
  have ht : FixedSpan.Integral (R X) := by intro i j; rw [right_entry]; exact hX _ _
  have hp := integral_act (integral_of_dvd (dvd_mul_right d b) hi) hl
  have hq := integral_act (integral_of_dvd (dvd_mul_left b d) hk) ht
  rw [projector U V x P]
  intro i j
  change ((d * b : ℤ) : ℂ) * block _ _ i j ∈ ints
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll, block_lr, block_rl, block_rr, mul_zero]
  · exact hp _ _
  · exact ints.zero_mem
  · exact ints.zero_mem
  · exact hq _ _

/-- Without any rank assumption the two denominators give a
certificate of rank at most the sum of the individual orbit ranks. -/
theorem certificate : Cert (M := B) (J) x
    (lieDenominator (B := B) U.V (point x) * lieDenominator (B := B) V.V (point x))
    (U.V.pointOrbitRank x + V.V.pointOrbitRank x) := by
  have hr := rational U V x
  have hc := closed U V x
  have hg := grading_mem U V x
  obtain ⟨P, _⟩ := exists_projector_lie ((J).polarized x x ((J).covers x)) hr hc hg
  exact ⟨axes U V x, P, hr, hc, hg, rank_le U V x, clears_axes U V x P⟩

end
end ZilberPink.Coordinates.AdditiveCost

namespace ZilberPink.Coordinates.WeightedVariation

open Set GradingProjector RationalAdvance Dominant
noncomputable section

variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w)

theorem point_denominator_at_max {Y : Subvariety B.X} {x : B.X} (hx : x ∈ (Y : Set B.X))
    (h : U.V.pointOrbitRank x = U.V.data.a Y) :
    lieDenominator (B := B) U.V (point x) = lieDenominator (B := B) U.V Y :=
  (point_least U.V x (U.V.gradingProjector x)).unique
    (least_at_max U.V hx (U.V.group_of_max_orbit_smooth B.smooth hx h) (U.V.gradingProjector x))

/-- The constants depend on the two systems, and work simultaneously
on all irreducible closed inputs where the orbit dimensions add. -/
theorem additive_lieDenominator :
    ∃ C e : ℕ, ∀ Y : Subvariety B.X, (U.plus V).V.data.a Y = U.V.data.a Y + V.V.data.a Y →
    lieDenominator (B := B) (U.plus V).V Y ≤ C * (lieDenominator (B := B) U.V Y * lieDenominator (B := B) V.V Y)^e := by
  let W := (U.plus V).V
  obtain ⟨C, e, h⟩ := lieDenominator_of_exact_cert (M := B) W
  refine ⟨C, e, fun Y hY => ?_⟩
  obtain ⟨x, hx, he⟩ := (W.domain_isGreatest Y).1
  have hu := (U.V.domain_isGreatest Y).2 ⟨x, hx, rfl⟩
  have hv := (V.V.domain_isGreatest Y).2 ⟨x, hx, rfl⟩
  have hm : W.data.a (point x) ≤ U.V.data.a (point x) + V.V.data.a (point x) :=
    U.V.directSum_domain_le V.V (U.weight.trans V.weight.symm) (point x)
  simp only [Variation.domain_point] at hm
  change W.data.a Y = _ at hY
  have h₁ : U.V.pointOrbitRank x = U.V.data.a Y := by omega
  have h₂ : V.V.pointOrbitRank x = V.V.data.a Y := by omega
  have ht := AdditiveCost.certificate U V x
  rw [U.point_denominator_at_max hx h₁, V.point_denominator_at_max hx h₂, h₁, h₂, ← hY, ← he] at ht
  exact h hx (W.group_of_max_orbit_smooth B.smooth hx he) ht

/-- Additivity at this point suffices. Neither factor needs to have
maximal rank on the base, and no ideal simplicity is required. -/
theorem additive_point_denominator :
    ∃ C e : ℕ, ∀ (x : B.X) (N : ℕ), 1 ≤ N →
      (U.plus V).V.pointOrbitRank x = U.V.pointOrbitRank x + V.V.pointOrbitRank x →
      lieDenominator (B := B) U.V (point x) ≤ N → lieDenominator (B := B) V.V (point x) ≤ N →
      lieDenominator (B := B) (U.plus V).V (point x) ≤ C * N^e := by
  obtain ⟨C, e, h⟩ := U.additive_lieDenominator V
  refine ⟨C, 2 * e, fun x N _ hr hu hv => ?_⟩
  refine (h (point x) (by simpa only [Variation.domain_point] using hr)).trans ?_
  rw [pow_mul, pow_two]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hu hv) _)

private theorem sum_domain_le (L : List (WeightedVariation B.M w)) (Y : Subvariety B.X) :
    (sum L).V.data.a Y ≤ (L.map (fun U => U.V.data.a Y)).sum := by
  induction L with
  | nil =>
    obtain ⟨x, _, he⟩ := ((empty B.M w).V.domain_isGreatest Y).1
    change (empty B.M w).V.data.a Y ≤ 0
    rw [← he]
    apply le_of_eq
    apply Filtered.rank_eq_zero_of_le
    intro T _
    rw [Subsingleton.elim (α := Mat 0) T 0]
    exact Submodule.zero_mem _
  | cons U L ih =>
    change (U.plus (sum L)).V.data.a Y ≤ U.V.data.a Y + _
    have he : (U.plus (sum L)).V.data.a Y ≤ U.V.data.a Y + (sum L).V.data.a Y :=
      U.V.directSum_domain_le (sum L).V (U.weight.trans (sum L).weight.symm) Y
    exact he.trans (add_le_add le_rfl ih)

/-- Additivity on the full list suffices. No sublist conditions
or lower bounds on the individual orbit dimensions are needed. -/
theorem additive_list_denominator (L : List (WeightedVariation B.M w)) :
    ∃ C e : ℕ, ∀ (Y : Subvariety B.X) (N : ℕ),
      (sum L).V.data.a Y = (L.map (fun U => U.V.data.a Y)).sum →
      (∀ U ∈ L, lieDenominator (B := B) U.V Y ≤ N) → lieDenominator (B := B) (sum L).V Y ≤ C * N^e := by
  induction L with
  | nil =>
    refine ⟨1, 0, fun Y N _ _ => ?_⟩
    rw [pow_zero, mul_one]
    obtain ⟨x, hx, he⟩ := ((empty B.M w).V.domain_isGreatest Y).1
    change lieDenominator (B := B) (empty B.M w).V Y ≤ 1
    rw [← (empty B.M w).point_denominator_at_max hx he]
    exact (point_least (empty B.M w).V x ((empty B.M w).V.gradingProjector x)).2
      ⟨1, one_ne_zero, fun i => Fin.elim0 i, rfl⟩
  | cons U L ih =>
    obtain ⟨C, e, hC⟩ := ih
    obtain ⟨D, k, hD⟩ := U.additive_lieDenominator (sum L)
    refine ⟨D * C^k, (e + 1) * k, fun Y N ha hd => ?_⟩
    change (U.plus (sum L)).V.data.a Y = U.V.data.a Y + (L.map (fun V => V.V.data.a Y)).sum at ha
    have hl := sum_domain_le L Y
    have he : (U.plus (sum L)).V.data.a Y ≤ U.V.data.a Y + (sum L).V.data.a Y :=
      U.V.directSum_domain_le (sum L).V (U.weight.trans (sum L).weight.symm) Y
    have h₁ := hC Y N (by omega) (fun V hV => hd V (.tail U hV))
    have h₂ := hD Y (by omega)
    exact h₂.trans ((Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.mul_le_mul (hd U (.head L)) h₁) k)).trans_eq
      (by rw [pow_mul, pow_succ, show N * (C * N^e) = C * (N^e * N) by ring, mul_pow, mul_assoc]))

end
end ZilberPink.Coordinates.WeightedVariation
