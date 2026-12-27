import ZilberPink.MovingPeriods.QuotientBounds
import ZilberPink.PointBounds.Height
import ZilberPink.Isolation.PairEstimates

/-! # Omitting geometrically controlled pairs in the degree test -/

namespace ZilberPink.Coordinates.LinkCost

open Set Matrix GradingProjector EndHodge TripleCut HodgeSum Dominant WeightedVariation RationalAdvance
open private integral_matrix integral_act from ZilberPink.MovingPeriods.Projectors
open private trace_projection from ZilberPink.MovingPeriods.Frozen
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) (x : B.X)
local notation "J" => Variation.directSum U.V V.V (U.weight.trans V.weight.symm)
local notation "K" => Variation.directSum V.V U.V (V.weight.trans U.weight.symm)

private theorem swap_lie {T : Mat (U.r+V.r)} (h : T ∈ (J).pointLieSpace x) :
    block (second T) (first T) ∈ (K).pointLieSpace x := by
  let S := U.plus V
  obtain ⟨Y,hy⟩ := PairGain.lift_left S S x h
  have he := equal_projections (S.V.polarized x x (S.V.covers x)).basis hy
  change first (block T Y) = second (block T Y) at he
  rw [first_block,second_block] at he
  subst Y
  have hp := chartQuotient_plus (PairGain.right_chart U V x) (PairGain.left_chart U V x)
  obtain ⟨_,_,hm,_⟩ := hp.projection (U.weight.trans V.weight.symm)
  let R := (projRight U.r V.r).plus (projLeft U.r V.r)
  change ((S.plus S).V.pointLieSpace x).map R.l = (K).pointLieSpace x at hm
  have hh : R.l (block T T) ∈ (K).pointLieSpace x := hm.le (Submodule.mem_map_of_mem hy)
  rw [show R.l (block T T) = block (second T) (first T) from MTQuotient.l_plus_block _ _ _ _] at hh
  exact hh

private theorem swap_projector (X : Mat (U.r+V.r)) :
    let Y := act ((K).gradingProjector x) (block (second X) (first X))
    act ((J).gradingProjector x) X = block (second Y) (first Y) := by
  intro Y
  have hy : Y ∈ (K).pointLieSpace x := act_mem _ _
  symm
  apply trace_projection (J) x _ _ (swap_lie V U x hy)
  intro T ht
  let F := block (second X) (first X)
  have hh : (Y * block (second T) (first T)).trace = (F * block (second T) (first T)).trace :=
    projectLie_trace ((K).polarized x x ((K).covers x)) ((K).gradingProjector x) F (swap_lie U V x ht)
  rw [TripleCut.trace_block,TripleCut.trace_block] at hh
  simp only [F,first_block,second_block] at hh
  rw [show T = block (first T) (second T) from U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x ht,
    TripleCut.trace_block,TripleCut.trace_block,first_block,second_block]
  rw [add_comm,hh,add_comm]

private theorem swap_le : lieDenominator (B := B) (J) (point x) ≤ lieDenominator (B := B) (K) (point x) := by
  obtain ⟨d,hd,hi,he⟩ := (point_least (K) x ((K).gradingProjector x)).1
  refine (point_least (J) x ((J).gradingProjector x)).2 ⟨d,hd,integral_matrix fun X hX => ?_,he⟩
  have ht := integral_act hi (integral_block (integral_second hX) (integral_first hX))
  rw [swap_projector,block_smul]
  simpa only [second,first,map_smul] using integral_block (integral_second ht) (integral_first ht)

theorem denominator_comm :
    lieDenominator (B := B) (U.plus V).V (point x) = lieDenominator (B := B) (V.plus U).V (point x) :=
  le_antisymm (swap_le U V x) (swap_le V U x)

end
end ZilberPink.Coordinates.LinkCost

/-! ## Pairs whose projector cost is supplied by one individual factor -/

namespace ZilberPink.Coordinates.OrbitLoss

open Set Classical WeightedVariation RationalAdvance Dominant HorizontalDimension IrreducibleFactors
noncomputable section
variable {B : ModelObj} (U V : WeightedVariation B.M 0) (Y : Subvariety B.X) (x : B.X)
local notation "C" => B.product B
local notation "E" => whole B.X
local notation "L" => WeightedVariation.pullback (B.M.regular_fst B.M) U
local notation "R" => WeightedVariation.pullback (B.M.regular_snd B.M) V
local notation "J" => WeightedVariation.V (U.externalPair (A := B) (B := B) V)

/-- Here fullness is equality of Lie algebras. Simplicity is over
the rationals. Neither neatness nor a rank bound is needed. -/
def FullSimple (z : B.X) (F : WeightedVariation B.M 0) : Prop :=
  F.V.FullMonodromyLie B.smooth z ∧ NoProperRationalIdeal (lieSpace (F.V.rational_algebraicMonodromy z))

/-- An external moving quotient with a strict horizontal gap, or
a weak optimum in the square of the input with full first monodromy
and unchanged joint orbit increment over the second factor. -/
def CoveredPair : Prop :=
  (∃ Z : Subvariety (B.product B).X, (⟨x,x⟩ : (C).X) ∈ (Z : Set (C).X) ∧
    MovingQuotient (B := C) (L) (R) Z ∧
    min (genericHorizontalRank (B := B) V.V)
      (genericHorizontalRank (B := B) U.V + (V.V.data.a E - (R).V.data.a Z)) < U.V.data.a E) ∨
  (∃ Z ∈ optima (weakDefect (B := C) (J)) (inside (rectangle B Y Y)),
    (⟨x,x⟩ : (C).X) ∈ (Z : Set (C).X) ∧ (L).V.RestrictedFull (B := C) Z ∧
    (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x = (J).data.a Z - (R).V.data.a Z)

theorem CoveredPair.of_movingLink (h : U.MovingLink (A := B) (B := B) V x x)
    (hh : min (genericHorizontalRank (B := B) V.V)
      (genericHorizontalRank (B := B) U.V + (V.V.data.a E-V.V.pointOrbitRank x)) < U.V.data.a E) :
    CoveredPair (B := B) U V Y x := by
  obtain ⟨Z,hz,hm⟩ := h
  have hd : V.V.pointOrbitRank x ≤ (R).V.data.a Z := ((R).V.domain_isGreatest Z).2 ⟨_,hz,rfl⟩
  exact .inl ⟨Z,hz,hm,by omega⟩

/-- A correspondence inside the input square suffices even without
a horizontal gap. The point may have simultaneous losses. -/
theorem CoveredPair.of_correspondence {z : B.X} (hf : FullSimple (B := B) z U)
    {Z : Subvariety (B.product B).X} (hZ : Z ∈ inside (rectangle B Y Y))
    (hx : (⟨x,x⟩ : (C).X) ∈ (Z : Set (C).X)) (hp : 0 < (L).V.data.p Z)
    (ha : (L).V.data.a Z = U.V.data.a E) (hl : (J).data.a Z < U.V.data.a E + (R).V.data.a Z)
    (hc : 2*sdim Y - sdim Z < U.V.data.a E) :
    CoveredPair (B := B) U V Y x := by
  let f := B.M.regular_fst B.M
  let t : (C).X := ⟨z,z⟩
  have hs : Function.Surjective (fun b : (C).X => b.fst) := fun x => ⟨⟨x,z⟩,rfl⟩
  have hF : (L).V.FullMonodromyLie (C).smooth t :=
    (U.V.pullback_fullMonodromyLie_iff_of_dense (A := C) (B := B) f hs.denseRange t).mpr hf.1
  have hS : NoProperRationalIdeal (lieSpace ((L).V.rational_algebraicMonodromy t)) :=
    (congrArg NoProperRationalIdeal
      (U.V.pullback_monodromy_lie_of_dense (A := C) (B := B) f hs.denseRange t)).mpr hf.2
  have hg : (L).V.data.a (whole (C).X) = U.V.data.a E :=
    (U.V.pullback_ranks f B.smooth _).2.trans (congrArg U.V.data.a (f.imageClosure_whole hs.denseRange))
  let D : Subvariety (C).X := B.M.productVariety B.M Y Y
  have hd : sdim D = sdim Y + sdim Y := B.M.sdim_productVariety B.M Y Y
  obtain ⟨T,hT,hZT,hu,he⟩ := LinkCost.exists_weak_link (B := C) (L) (R) hF hS
    (show Z ≤ D from hZ) (ha.trans hg.symm) hp (hg.symm ▸ hl)
    (fun S hZS hSD => by
      have := (sdim_strictMono (C).smooth.1).monotone hSD
      exact lt_of_lt_of_le (show sdim S - sdim Z < (L).V.data.a (whole (C).X) by omega)
        (le_add_of_nonneg_right (sub_nonneg.mpr ((R).V.domain_mono hZS))))
  refine .inr ⟨T,hT,hZT hx,hu,?_⟩
  have hi := ((MovingField.right (B := C) (L) (R)).equal_on (A := C) he.le).1
    (point ⟨x,x⟩) (singleton_subset_iff.mpr (hZT hx))
  rw [Variation.domain_point,Variation.domain_point] at hi
  change (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x at hi
  change (J).data.a T = (R).V.data.a T at he
  rw [hi,he,sub_self,sub_self]

open GradingProjector

theorem coveredPair_lift {z : B.X} (hf : FullSimple (B := B) z U) :
    ∃ D e : ℕ, ∀ x, CoveredPair (B := B) U V Y x → ∀ N s, Cert (M := B) V.V x N s →
      Cert (M := B) (U.plus V).V x (D*(1+N)^e) (s + (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x) := by
  obtain ⟨D,e,hD⟩ := LinkCost.cert_on_weak (B := C) (L) (R) (whole (C).X).isClosed
  obtain ⟨F,k,hF⟩ := LinkCost.cert_on_weak (B := C) (L) (R) (rectangle_closed Y Y)
  refine ⟨max D F, max e k, fun x h N s hs => ?_⟩
  let b : (C).X := ⟨x,x⟩
  have hp : 1 ≤ 1+N := by omega
  rcases h with ⟨Z,hb,hm,hh⟩ | ⟨Z,ho,hb,hu,hi⟩
  · obtain ⟨T,hT,hZT,hu,he⟩ := U.weak_of_quotient (A := B) (B := B) V hf.1 hf.2 hm hh
    have hi : (J).pointOrbitRank b - (R).V.pointOrbitRank b = (J).data.a T - (R).V.data.a T := by
      have ht : (J).pointOrbitRank b = (R).V.pointOrbitRank b := hm.point hb
      rw [ht,he,sub_self,sub_self]
    have hc := hD T hT hu b (hZT hb) hi N s hs
    exact hc.mono (Nat.mul_le_mul (le_max_left ..) (pow_le_pow_right₀ hp (le_max_left ..))) le_rfl
  have hc := hF Z ho hu b hb hi N s hs
  exact hc.mono (Nat.mul_le_mul (le_max_right ..) (pow_le_pow_right₀ hp (le_max_right ..))) le_rfl

/-- A bounded certificate can allow exactly the missing partner rank. -/
theorem coveredPair_cert {z : B.X} (hf : FullSimple (B := B) z U) :
    ∃ N : ℕ, ∀ x ∈ (Y : Set B.X), CoveredPair (B := B) U V Y x →
      Cert (M := B) (U.plus V).V x N (V.V.data.a Y + (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x) := by
  obtain ⟨D,e,hD⟩ := coveredPair_lift (B := B) U V Y hf
  refine ⟨D*(1+lieDenominator (B := B) V.V Y)^e,fun x hx h => hD x h _ _ ?_⟩
  obtain ⟨S,P,_,hr,hc,hg,he,d,hd,hi,hn⟩ := chart_certificate V.V (V.V.covers x) hx
  exact ⟨S,P,hr,hc,hg,he.le,d,hd,hn.le,hi⟩

theorem coveredPair_bound {z : B.X} (hf : FullSimple (B := B) z U) :
    ∃ D e : ℕ, ∀ x, CoveredPair (B := B) U V Y x →
      lieDenominator (B := B) (U.plus V).V (point x) ≤ D*(1+lieDenominator (B := B) V.V (point x))^e := by
  obtain ⟨D,e,hD⟩ := coveredPair_lift (B := B) U V Y hf
  obtain ⟨F,k,hF⟩ := LinkCost.denominator_of_lift (B := B) U V D e
  exact ⟨F,k,fun x h => hF x (hD x h)⟩

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Omitting linked pairs in the polynomial degree test

Individual losses still require the original estimate.
The other denominator tests need only be made on pairs
without a geometric witness in either order.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set Classical WeightedVariation RationalAdvance ConjugateCount IrreducibleFactors
noncomputable section
variable {B : ModelObj} (H : Finset (WeightedVariation B.M 0)) (Y : Subvariety B.X) (T : Set B.X)
local notation "W" => WeightedVariation B.M 0

def UncoveredDenominators (x : B.X) (N : ℕ) : Prop :=
  (∀ U ∈ H, U.V.pointOrbitRank x < U.V.data.a Y → lieDenominator (B := B) U.V (point x) ≤ N) ∧
  ∀ U V : W, [U,V].Sublist H.toList → (U.plus V).V.pointOrbitRank x < (U.plus V).V.data.a Y →
    (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x →
    ¬ CoveredPair (B := B) U V Y x → ¬ CoveredPair (B := B) V U Y x →
    lieDenominator (B := B) (U.plus V).V (point x) ≤ N

def UncoveredPairDegreeBound : Prop :=
  ∀ R : Finset ℂ, ∃ S : Finset ℂ, R ⊆ S ∧ ∃ a k : ℕ, ∀ x ∈ T, ∀ j, B.M.rep x j ≠ 0 →
    let d := relDegree S (B.M.chart j x)
    0 < d → UncoveredDenominators (B := B) H Y x ((1+a)*(1+d)^k)

theorem bound_covered_pairs {z : B.X} (hf : ∀ U ∈ H, NeatFactor (B := B) z U) :
    ∃ C e : ℕ, ∀ x ∈ (Y : Set B.X), ∀ N : ℕ, 1 ≤ N → UncoveredDenominators (B := B) H Y x N →
      LosingDenominators (B := B) H.toList Y (point x) ((1+C)*N^(1+e)) := by
  let I := ↥H × ↥H
  choose A k hk using (fun i : I => coveredPair_bound (B := B) i.1.val i.2.val Y (z := z)
    ⟨(hf _ i.1.property).full, (hf _ i.1.property).simple⟩)
  obtain ⟨e,he⟩ := Finite.exists_le k
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i : I => A i*(2+lieDenominator (B := B) i.2.val.V Y)^(k i))
  refine ⟨C,e,fun x hx N hn h => ?_⟩
  let M := (1+C)*N^(1+e)
  have hM : N ≤ M := (le_self_pow₀ hn (by omega)).trans (le_mul_of_one_le_left' (by omega))
  have covered (U V : W) (hu : U ∈ H) (hv : V ∈ H) (hh : CoveredPair (B := B) U V Y x) :
      lieDenominator (B := B) (U.plus V).V (point x) ≤ M := by
    let i : I := (⟨U,hu⟩,⟨V,hv⟩)
    let t := lieDenominator (B := B) V.V Y
    have ht : 1+lieDenominator (B := B) V.V (point x) ≤ (2+t)*N := by
      have hb : 1 + N + t ≤ (2+t)*N := by
        have := le_mul_of_one_le_right' (a := t) hn
        rw [add_mul]
        omega
      apply le_trans _ hb
      by_cases hl : V.V.pointOrbitRank x < V.V.data.a Y
      · have := h.1 V hv hl
        omega
      have ha : V.V.pointOrbitRank x = V.V.data.a Y :=
        le_antisymm ((V.V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩) (le_of_not_gt hl)
      rw [V.point_denominator_at_max (B := B) hx ha]
      unfold t
      omega
    calc
      _ ≤ A i * (1+lieDenominator (B := B) V.V (point x))^(k i) := hk i x hh
      _ ≤ A i * ((2+t)*N)^(k i) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ = (A i * (2+t)^(k i))*N^(k i) := by rw [mul_pow,mul_assoc]
      _ ≤ M := Nat.mul_le_mul ((hC i).trans (by omega))
        (pow_le_pow_right₀ hn ((he i).trans (by omega)))
  constructor
  · intro U hu hl
    rw [Variation.domain_point] at hl
    exact (h.1 U (Finset.mem_toList.mp hu) hl).trans hM
  intro U V hp hd hl
  have hu := Finset.mem_toList.mp (hp.subset (show U ∈ [U,V] by simp))
  have hv := Finset.mem_toList.mp (hp.subset (show V ∈ [U,V] by simp))
  by_cases h₁ : CoveredPair (B := B) U V Y x
  · exact covered U V hu hv h₁
  by_cases h₂ : CoveredPair (B := B) V U Y x
  · rw [LinkCost.denominator_comm U V x]
    exact covered V U hv hu h₂
  simp only [Variation.domain_point] at hd hl
  exact (h.2 U V hp hd hl h₁ h₂).trans hM

variable {H Y T}

theorem UncoveredPairDegreeBound.pairs {z : B.X} (h : UncoveredPairDegreeBound (B := B) H Y T)
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U) (ht : T ⊆ Y) :
    PairDegreeBound (B := B) H.toList Y T := by
  obtain ⟨C,e,hC⟩ := bound_covered_pairs H Y hf
  intro R
  obtain ⟨S,hS,a,k,hk⟩ := h R
  let M := (1+C)*(1+a)^(1+e)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by omega) (one_le_pow₀ (by omega))
  refine ⟨S,hS,M-1,k*(1+e),?_⟩
  intro x hx j hj d hd
  have hn : 1 ≤ (1+a)*(1+d)^k := one_le_mul_of_one_le_of_one_le (by omega) (one_le_pow₀ (by omega))
  rw [show 1+(M-1) = M by omega,show M = (1+C)*(1+a)^(1+e) from rfl,mul_assoc,pow_mul,←mul_pow]
  exact hC x (ht hx) _ hn (hk x hx j hj hd)

theorem PairDegreeBound.uncovered (h : PairDegreeBound (B := B) H.toList Y T) :
    UncoveredPairDegreeBound (B := B) H Y T := by
  intro R
  obtain ⟨S,hS,a,k,hk⟩ := h R
  refine ⟨S,hS,a,k,?_⟩
  intro x hx j hj d hd
  obtain ⟨h₁,h₂⟩ := hk x hx j hj hd
  simp only [Variation.domain_point] at h₁ h₂
  exact ⟨fun U hu => h₁ U (Finset.mem_toList.mpr hu),fun U V hp hr hl _ _ => h₂ U V hp hr hl⟩

end
end ZilberPink.Coordinates.OrbitLoss

/-! ## Horizontal bound on the dimension at an isolated drop -/

namespace ZilberPink.Coordinates.LinkCost
open Set OrbitLoss WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) {Y : Subvariety B.X} {x : B.X}
local notation "E" => whole B.X
local notation "J" => WeightedVariation.V (U.plus V)
local notation "α" => U.V.data.a E
local notation "β" => V.V.data.a E
local notation "h₁" => genericHorizontalRank (B := B) U.V
local notation "h₂" => genericHorizontalRank (B := B) V.V

/-- Intersect the ambient special closure of the point with the input.
The input need not be smooth. -/
theorem isolated_dimension (hx : x ∈ (J).maximalDropsIn Y) (ha : U.V.pointOrbitRank x = α) :
    sdim Y ≤ min h₂ (h₁ + (β - V.V.pointOrbitRank x)) := by
  letI := B.M.noetherian
  obtain ⟨Z,hZ,hxZ,hg⟩ := (J).exists_special_above B.smooth.1 (point x)
  have hj := (J).domain_eq_smooth B.smooth hxZ hg.symm
  rw [Variation.domain_point] at hj
  have hu : U.V.data.a Z = α := le_antisymm (U.V.domain_mono (le_whole _))
    ((U.V.domain_isGreatest Z).2 ⟨x,hxZ rfl,ha⟩)
  have hv := (V.V.domain_isGreatest Z).2 ⟨x,hxZ rfl,rfl⟩
  have hc := special_codim U V hZ hu
  obtain ⟨T,hT,ht⟩ := exists_maximal_inside (Y.isClosed.inter Z.isClosed)
    (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hx.1,hxZ rfl⟩)
  have hd := B.dim_inter_component hT
  have he : T = point x := by
    apply hx.2.2 T (hT.1.trans inter_subset_left) (ht rfl)
    apply lt_of_le_of_lt _ hx.2.1
    rw [Variation.source_defect_sdim,Variation.source_defect_point]
    have := (J).domain_mono (show T ≤ Z from hT.1.trans inter_subset_right)
    have : 0 ≤ sdim T := Int.natCast_nonneg _
    omega
  rw [he,B.point_dim] at hd
  omega

theorem positive_excess (hx : x ∈ (J).maximalDropsIn Y) (ha : U.V.pointOrbitRank x = α)
    (hj : (J).data.a Y = α + V.V.data.a Y) (hm : (J).pointOrbitRank x = V.V.pointOrbitRank x)
    (hh : min h₂ (h₁ + (β - V.V.pointOrbitRank x)) < α) :
    V.V.data.a Y + (J).pointOrbitRank x - V.V.pointOrbitRank x < (J).data.e Y := by
  have := isolated_dimension U V hx ha
  rw [Variation.source_defect_sdim,hj,hm]
  omega

end
end ZilberPink.Coordinates.LinkCost
