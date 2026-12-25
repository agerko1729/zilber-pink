import ZilberPink.MovingPeriods.Horizontal
import ZilberPink.MovingPeriods.VeryGeneral

/-!
# Denominator costs of independent fibers

When the first point Lie algebra contributes its entire axis, the
joint trace projector acts separately on the two diagonal blocks.
At an anchor of maximal orbit dimension for a fully moving,
rationally simple system, this holds for every lower-rank partner.
-/

namespace ZilberPink.Coordinates.FrozenOne
open Set Matrix EndHodge GradingProjector PairGain HodgeSum RationalAdvance Dominant
open private integral_matrix integral_act ints from ZilberPink.MovingPeriods.Projectors
noncomputable section
variable {B : ModelObj} {w : ℤ}

private theorem left_entry {r s : ℕ} (X : Mat (r+s)) (i j : Fin r) :
    (projLeft r s).l X i j = X (Fin.castAdd s i) (Fin.castAdd s j) := by
  simp [MTQuotient.l_apply,projLeft,MTQuotient.byIndex,Matrix.mul_apply]

private theorem left_trace {r s : ℕ} (X : Mat (r+s)) (T : Mat r) :
    (X * block T (0 : Mat s)).trace = ((projLeft r s).l X * T).trace := by
  change (∑ i, (X * block T (0 : Mat s)) i i) = ∑ i, ((projLeft r s).l X * T) i i
  simp [Matrix.mul_apply,Fin.sum_univ_add,left_entry]

private theorem trace_projection {r : ℕ} (V : Variation B.M r) (x : B.X)
    (X Y : Mat r) (hy : Y ∈ V.pointLieSpace x)
    (he : ∀ T ∈ V.pointLieSpace x, (Y*T).trace = (X*T).trace) :
    Y = act (V.gradingProjector x) X := by
  let h := V.polarized x x (V.covers x)
  let P := V.gradingProjector x
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro T
  change (Y*T).trace = (projectLie h P X * T).trace
  rw [projectLie_selfAdjoint,←he _ (projectLie_mem h P T),←projectLie_selfAdjoint,projectLie_fixes h P hy]

variable (U V : WeightedVariation B.M w) (x : B.X)
local notation "L" => MTQuotient.l (projLeft U.r V.r)
local notation "R" => MTQuotient.l (projRight U.r V.r)
local notation "J" => WeightedVariation.V (U.plus V)

theorem independent_projector (ha : axisLeft U V x = U.V.pointLieSpace x) (X : Mat (U.r+V.r)) :
    act ((J).gradingProjector x) X =
      block (act (U.V.gradingProjector x) (L X)) (act (V.V.gradingProjector x) (R X)) := by
  have hl (T) (hT : T ∈ U.V.pointLieSpace x) : block T 0 ∈ (J).pointLieSpace x :=
    (mem_left U V x T).mp (ha.ge hT)
  have hr (T) (hT : T ∈ V.V.pointLieSpace x) : block 0 T ∈ (J).pointLieSpace x := by
    obtain ⟨A,hA⟩ := lift_right U V x hT
    rw [←show block A T - block A (0 : Mat V.r) = block 0 T by rw [block_sub,sub_self,sub_zero]]
    exact ((J).pointLieSpace x).sub_mem hA (hl A (project_first U V x hA))
  let Y : Mat (U.r+V.r) := act ((J).gradingProjector x) X
  have hY : Y ∈ (J).pointLieSpace x := act_mem _ _
  have hb : Y = block (L Y) (R Y) := U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x hY
  have ht (T : Mat (U.r+V.r)) (hT : T ∈ (J).pointLieSpace x) : (Y*T).trace = (X*T).trace :=
    projectLie_trace ((J).polarized x x ((J).covers x)) ((J).gradingProjector x) X hT
  rw [hb] at hY
  refine hb.trans (congrArg₂ block ?_ ?_)
  · apply trace_projection U.V x _ _ (project_first U V x hY)
    intro T hT
    rw [←left_trace,←left_trace,ht _ (hl T hT)]
  apply trace_projection V.V x _ _ (project_second U V x hY)
  intro T hT
  rw [←right_trace,←right_trace,ht _ (hr T hT)]

/-- An independent axis gives a product bound in the original integral
markings. No simplicity or genericity hypotheses are needed. -/
theorem independent_denominator (ha : axisLeft U V x = U.V.pointLieSpace x) :
    lieDenominator (B:=B) (J) (point x) ≤
      lieDenominator (B:=B) U.V (point x) * lieDenominator (B:=B) V.V (point x) := by
  obtain ⟨d,hd,hi,he⟩ := (point_least U.V x (U.V.gradingProjector x)).1
  obtain ⟨b,hb,hk,hf⟩ := (point_least V.V x (V.V.gradingProjector x)).1
  refine (point_least (J) x ((J).gradingProjector x)).2
    ⟨d*b,mul_ne_zero hd hb,integral_matrix fun X hX => ?_,by rw [Int.natAbs_mul,he,hf]⟩
  have hl : FixedSpan.Integral (L X) := by intro i j; rw [left_entry]; exact hX _ _
  have hr : FixedSpan.Integral (R X) := by intro i j; rw [right_entry]; exact hX _ _
  have hp := integral_act (integral_of_dvd (dvd_mul_right d b) hi) hl
  have hq := integral_act (integral_of_dvd (dvd_mul_left b d) hk) hr
  rw [independent_projector U V x ha]
  intro i j
  change ((d*b:ℤ):ℂ) * block _ _ i j ∈ ints
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll,block_lr,block_rl,block_rr,mul_zero]
  · exact hp _ _
  · exact ints.zero_mem
  · exact ints.zero_mem
  · exact hq _ _

private theorem denominator_right (ha : axisLeft U V x = U.V.pointLieSpace x) :
    lieDenominator (B:=B) V.V (point x) ≤ lieDenominator (B:=B) (J) (point x) := by
  obtain ⟨d,hd,hi,he⟩ := (point_least (J) x ((J).gradingProjector x)).1
  refine (point_least V.V x (V.V.gradingProjector x)).2 ⟨d,hd,integral_matrix fun X hX => ?_,he⟩
  let T := block (0 : Mat U.r) X
  have ht : FixedSpan.Integral T := by
    intro i j
    change block (0 : Mat U.r) X i j ∈ ints
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [block_ll,block_lr,block_rl,block_rr,Matrix.zero_apply]
    · exact ints.zero_mem
    · exact ints.zero_mem
    · exact ints.zero_mem
    · exact hX _ _
  have hp := integral_act hi ht
  rw [independent_projector U V x ha,show R T = X from (projRight _ _).l_eq (project_right _ _)] at hp
  intro i j
  have hh := hp (Fin.natAdd U.r i) (Fin.natAdd U.r j)
  change (d:ℂ) * block _ _ _ _ ∈ ints at hh
  rw [block_rr] at hh
  exact hh

open WeightedVariation RankSections OrbitLoss
variable {A : ModelObj} (W : WeightedVariation A.M w) (u : A.X)
local notation "E" => whole B.X
local notation "T" => WeightedVariation.pullback (B.M.regular_const A.M u) W

/-- A generic anchor is independent of any smaller-rank partner,
even if the latter belongs to a system on another base. -/
theorem independent_of_smaller
    (hf : W.V.FullMonodromyLie A.smooth u)
    (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy u)))
    (hu : W.V.pointOrbitRank u = W.V.data.a (whole A.X))
    (hx : V.V.pointOrbitRank x < W.V.pointOrbitRank u) :
    axisLeft (T) V x = (T).V.pointLieSpace x := by
  let F := pullback (A.M.regular_const B.M x) V
  change axisLeft W F u = W.V.pointLieSpace u
  refine (PairLoss.simple_axisLeft W F hf hs hu).resolve_left fun he => ?_
  have ht := (MovingField.left W F).orbit_le (point u)
  rw [Variation.domain_point,Variation.domain_point] at ht
  have hj := rank_axisLeft W F u
  rw [he,Filtered.rank,bot_inf_eq,sub_self] at hj
  change F.V.pointOrbitRank u < W.V.pointOrbitRank u at hx
  omega

open ConjugateCount
local notation "K" => WeightedVariation.V (WeightedVariation.plus (T) V)
variable (hf : W.V.FullMonodromyLie A.smooth u)
    (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy u)))
    (hu : W.V.pointOrbitRank u = W.V.data.a (whole A.X))

include hf hs hu in
/-- If the partner has smaller orbit dimension than the simple
anchor, its optimality descends. Its denominator and the joint
one differ by at most the anchor's own cost. -/
theorem smaller_partner {Y : Subvariety B.X} (hx : x ∈ optimalPoints (K) Y)
    (hr : V.V.pointOrbitRank x < W.V.pointOrbitRank u) :
    x ∈ optimalPoints V.V Y ∧
      lieDenominator (B:=B) V.V (point x) ≤ lieDenominator (B:=B) (K) (point x) ∧
      lieDenominator (B:=B) (K) (point x) ≤
        lieDenominator (B:=A) W.V (point u) * lieDenominator (B:=B) V.V (point x) := by
  have ha := independent_of_smaller V x W u hf hs hu hr
  have he : lieDenominator (B:=B) (T).V (point x) = lieDenominator (B:=A) W.V (point u) :=
    (point_least (T).V x (W.V.gradingProjector u)).unique (point_least W.V u (W.V.gradingProjector u))
  refine ⟨⟨hx.1,fun Z hZ hl => ?_⟩,denominator_right _ _ _ ha, he ▸ independent_denominator _ _ _ ha⟩
  have ht := hx.2 Z hZ hl
  rw [Variation.source_defect_point,Variation.source_defect_sdim] at ht ⊢
  have hp := rank_axisLeft (T) V x
  rw [ha] at hp
  change (K).pointOrbitRank x - V.V.pointOrbitRank x = W.V.pointOrbitRank u at hp
  have hi : (K).data.a Z ≤ (T).V.data.a Z + V.V.data.a Z := (T).V.directSum_domain_le V.V ((T).weight.trans V.weight.symm) Z
  obtain ⟨y,_,hy⟩ := ((T).V.domain_isGreatest Z).1
  change W.V.pointOrbitRank u = _ at hy
  omega


include hf hs hu in
/-- When the generic orbit dimension on the input is smaller than
the anchor's, the optimal points themselves agree. Both degree
estimates transfer with the same exponent. -/
theorem transfer_smaller {Y : Subvariety B.X} (hl : V.V.data.a Y < W.V.pointOrbitRank u) :
    ((optimalPoints (K) Y).Finite ↔ (optimalPoints V.V Y).Finite) ∧
      (DegreeEstimate (K) Y ↔ DegreeEstimate V.V Y) := by
  have hc {y : B.X} (hy : y ∈ optimalPoints (K) Y) :=
    smaller_partner V y W u hf hs hu hy (((V.V.domain_isGreatest Y).2 ⟨y,hy.1 rfl,rfl⟩).trans_lt hl)
  have hi : optimalPoints V.V Y ⊆ optimalPoints (K) Y :=
    fun _ hy => (MovingField.right (T) V).optima_subset B.smooth _ hy
  have he : optimalPoints (K) Y = optimalPoints V.V Y := subset_antisymm (fun _ h => (hc h).1) hi
  refine ⟨iff_of_eq (congrArg Set.Finite he),?_,?_⟩
  · intro h S
    obtain ⟨C,b,hC⟩ := h S
    exact ⟨C,b,fun y hy j hj hd => (hc (hi hy)).2.1.trans (hC y (hi hy) j hj hd)⟩
  intro h S
  obtain ⟨C,b,hC⟩ := h S
  let D := lieDenominator (B:=A) W.V (point u)
  refine ⟨D*C,b,fun y hy j hj hd => ?_⟩
  rw [mul_assoc]
  exact (hc hy).2.2.trans (Nat.mul_le_mul_left D (hC y (hc hy).1 j hj hd))

/-- Under the horizontal bound (including when the full orbit
dimension is less than twice the base dimension), freezing a
maximal-rank anchor preserves conjugate strict drop. -/
theorem simple_anchor_conjugate (z : B.X) (hV : V.V.FullMonodromyLie B.smooth z)
    (hI : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy z)))
    (hd : 0 < sdim E) (hz : V.V.pointOrbitRank z = V.V.data.a E)
    (hp : ∀ Y : Subvariety B.X, z ∈ (Y : Set B.X) → 0 < sdim Y → 0 < V.V.data.p Y)
    (hh : pointHorizontalRank (B:=B) V.V z < 2 * sdim E) (h : ConjugateDrop V.V E) :
    ConjugateDrop (V.V.frozenPair z) E := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := conjugate_shared_motion V z hV
  refine ⟨P ∪ Q,fun σ hσ s hs y hy hm => ?_⟩
  rcases ((V.V.domain_isGreatest E).2 ⟨y,mem_univ y,rfl⟩).lt_or_eq with hl|hl
  · have he := (smaller_partner V y V z hV hI hz hy (hl.trans_eq hz.symm)).1
    have ht := hP σ (fun _ h' => hσ _ (Finset.mem_union_left _ h')) s hs y he hm
    have hr := (MovingField.right (V.freeze z) V).increment B.smooth (le_whole (point (s y)))
    change (V.V.frozenPair z).data.a (point (s y)) - V.V.data.a (point (s y)) ≤
      (V.V.frozenPair z).data.a E - V.V.data.a E at hr
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim] at ht ⊢
    omega
  exact hQ σ (fun _ h' => hσ _ (Finset.mem_union_right _ h')) s hs y
    (maximal_motion V hV hI hd hp hy hl ((min_le_left ..).trans_lt hh))

end
end ZilberPink.Coordinates.FrozenOne
