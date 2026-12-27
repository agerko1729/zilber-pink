import ZilberPink.TernaryDescent.ThreePoints

/-!
# The remaining polynomial estimate on the three-punctured sphere

For the moving adjoint with one frozen algebraic fiber,
`MovingProjectorBound` asks for a bound on the denominator of the
same canonical projector as in `Permuted.frozen_comparison`.
The last theorem proves equivalence with `ThreePointBound`. The
estimate itself remains a hypothesis.
-/

/-!
## Clearing the point Lie projector

At a singleton the least native denominator is the least absolute
value of a nonzero integer clearing the canonical grading projector.
-/

namespace ZilberPink.Coordinates.Variation
open RationalAdvance Set WeightedVariation
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (x : A.X)

theorem lieDenominator_point_le_iff (N : ℕ) :
    lieDenominator (B := A) V (ZilberPink.point x) ≤ N ↔
      ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d : ℂ) • (V.gradingProjector x).val) ∧ d.natAbs ≤ N := by
  constructor
  · intro h
    obtain ⟨y, hy, _, P, d, hd, hi, he⟩ := lieDenominator_spec (B := A) V (ZilberPink.point x)
    change y = x at hy
    subst y
    have hp := (V.gradingProjector x).unique P (EndHodge.polarized (V.polarized x x (V.covers x)))
    exact ⟨d, hd, hp.symm ▸ hi, he.le.trans h⟩
  rintro ⟨d, hd, hi, h⟩
  obtain ⟨y, hy, he⟩ := (V.group_isGreatest (ZilberPink.point x)).1
  change y = x at hy
  subst y
  exact (lieDenominator_le (B := A) V ⟨x, mem_singleton x, he, V.gradingProjector x, d, hd, hi, rfl⟩).trans h

variable {V x}

/-- Under full monodromy the moving representation retains even the
joint orbit rank with a specified frozen fiber. -/
theorem FullMonodromyLie.frozen_moving_rank {z : A.X} (h : V.FullMonodromyLie A.smooth z)
    (D : V.MonodromySplit A.smooth z) (b x : A.X) :
    (V.frozenPair b).pointOrbitRank x = (D.moving.variation.frozenPair b).pointOrbitRank x := by
  let W := D.moving.variation
  have he (t : A.X) : V.pointOrbitRank t = W.pointOrbitRank t := by
    rw [←V.domain_point t, ←W.domain_point t, h.moving_orbit D]
  have hr := V.endSubsystem_representation A.smooth z D.moving
  exact point_rank_plus_of_representation (U := V.asWeighted.freeze b) (A := W.asWeighted.freeze b)
    (V := V.asWeighted) (B := W.asWeighted) (hr.pullback (A.M.regular_const A.M b)) hr x (he b) (he x)

end
end ZilberPink.Coordinates.Variation

/-!
## A denominator test on the moving system

A single base mark suffices. The polynomial may depend on the
frozen algebraic point. No regularity or maximality is required.
-/

namespace ZilberPink.Coordinates.SpinProduct
open Set AffinePrincipal Descent ConjugateCount Fuchsian.SpinSquare
open private point_iff_coords exists_iso from ZilberPink.TernaryDescent.ThreePoints
noncomputable section

local notation "A₃" => obj twicePolynomial twicePolynomial_ne_zero
local notation "B₃" => ThreePointOptima.base {0, 1}

private theorem exists_marked_iso : ∃ F : (B₃).RegularIso A₃,
    (∀ x, (B₃).M.AlgebraicPoint x ↔ (A₃).M.AlgebraicPoint (F.map x)) ∧
      ∀ x, coord (F.map x) 0 = AffineLine.coord x := by
  rw [←twice_punctures]
  exact exists_iso

private theorem single_degree {v : Vec 1} (hv : IsAlgebraic ℚ (v 0)) :
    (minpoly ℚ (v 0)).natDegree = coordinateDegree v := by
  have he : range v = {v 0} := Set.Subset.antisymm
    (by rintro _ ⟨i, rfl⟩; rw [Subsingleton.elim i 0]; exact mem_singleton _) (singleton_subset_iff.mpr (mem_range_self 0))
  rw [coordinateDegree, he, IntermediateField.adjoin.finrank hv.isIntegral]

variable {r : ℕ}

def FrozenProjectorBound (V : Variation (B₃).M r) (b : (B₃).X) : Prop :=
  ∃ a k : ℕ, ∀ x, (B₃).M.AlgebraicPoint x → (V.frozenPair b).highOrbitLoss (B:=B₃) x →
    ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • ((V.frozenPair b).gradingProjector x).val) ∧
      d.natAbs ≤ a * (minpoly ℚ (AffineLine.coord x)).natDegree^k

theorem frozenProjectorBound_iff {V : Variation (B₃).M r} (h : FullTernary (A:=B₃) V)
    {b : (B₃).X} (hb : (B₃).M.AlgebraicPoint b) :
    FrozenProjectorBound V b ↔ (V.frozenPair b).FiniteOptima := by
  let W := V.frozenPair b
  constructor
  · rintro ⟨a, k, ha⟩
    obtain ⟨F, hF, hc⟩ := exists_marked_iso
    let U := V.pullback F.inverse
    let T := U.frozenPair (F.map b)
    have hr (x : (A₃).X) : T.pointOrbitRank x = W.pointOrbitRank (F.map.symm x) := by
      change (V.frozenPair (F.map.symm (F.map b))).pointOrbitRank (F.map.symm x) = _
      rw [F.map.symm_apply_apply]
    have ht : T.data.a (whole (A₃).X) ≤ W.data.a (whole (B₃).X) := by
      obtain ⟨x, _, he⟩ := (T.domain_isGreatest (whole (A₃).X)).1
      rw [←he, hr]
      exact (W.domain_isGreatest (whole (B₃).X)).2 ⟨_, mem_univ _, rfl⟩
    have hf : T.FiniteOptima := by
      apply (arithmetic_frozen_criterion twicePolynomial_algebraic (h.pull_iso F) ((hF b).mp hb)).mpr
      refine ⟨a, k, fun x hx hl => ?_⟩
      have hull : W.highOrbitLoss (B:=B₃) (F.map.symm x) := by
        change T.highOrbitLoss (B:=A₃) x at hl
        rw [Variation.highOrbitLoss, Variation.domain_point, hr] at hl
        rw [Variation.highOrbitLoss, Variation.domain_point]
        exact hl.trans ht
      have hx' := (hF (F.map.symm x)).mpr (by rwa [F.map.apply_symm_apply])
      obtain ⟨d, hd, hi, hle⟩ := ha (F.map.symm x) hx' hull
      have he : (T.gradingProjector x).val = (W.gradingProjector (F.map.symm x)).val := by
        change ((V.frozenPair (F.map.symm (F.map b))).gradingProjector (F.map.symm x)).val = _
        rw [F.map.symm_apply_apply]
      have hq : coord x 0 = AffineLine.coord (F.map.symm x) := by
        simpa only [F.map.apply_symm_apply] using hc (F.map.symm x)
      have hs := ((point_iff_coords twicePolynomial_algebraic twicePolynomial_ne_zero x).mp hx) 0
      rw [←hq, single_degree hs] at hle
      exact (T.lossCost_le_native (B:=A₃) hl).trans
        ((T.lieDenominator_point_le_iff (A:=A₃) x _).mpr ⟨d, hd, by rw [he]; exact hi, hle⟩)
    refine W.finiteOptima_of_matching_ranks (A:=B₃) ?_ (hf.regular_pullback F.regular (A₃).smooth)
    intro x
    rw [Variation.pullback_pointOrbitRank, hr, F.map.symm_apply_apply]
  intro hf
  have ht : {x | W.highOrbitLoss (B:=B₃) x}.Finite := by
    simpa only [Variation.highOrbitLoss, Variation.domain_point] using
      (W.finiteOptima_iff_loss_two (B:=B₃) (AffineLine.sdim_whole _).le).mp hf
  obtain ⟨a, ha⟩ := (ht.image (fun x => RationalAdvance.lieDenominator (B:=B₃) W (ZilberPink.point x))).bddAbove
  refine ⟨a, 0, fun x _ hx => (W.lieDenominator_point_le_iff (A:=B₃) x _).mp ?_⟩
  simpa only [pow_zero, mul_one] using ha ⟨x, hx, rfl⟩

def MovingProjectorBound (z : (B₃).X) : Prop :=
  ∀ (r : ℕ) (V : Variation (B₃).M r) (E : V.MonodromySplit (B₃).smooth z), Permuted.TernaryIdeals E →
    ∀ b, (B₃).M.AlgebraicPoint b → FrozenProjectorBound E.moving.variation b

theorem threePointBound_iff_moving (z : (B₃).X) : ThreePointBound ↔ MovingProjectorBound z := by
  rw [threePointBound_iff]
  constructor
  · intro h r V E hE b hb
    have hT := full_moving (A:=B₃) (D:=E) hE
    exact (frozenProjectorBound_iff hT hb).mpr (h _ _ rfl hT b hb)
  rintro h r V _ ⟨y, F, hF, hV⟩ b hb
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth (B₃).smooth z
  have ht := hF.change_mark E
  have hm := (frozenProjectorBound_iff (full_moving ht) hb).mp (h _ V E ht b hb)
  exact (V.frozenPair b).finiteOptima_of_matching_ranks (A:=B₃)
    ((hV.at_point z).frozen_moving_rank (A:=B₃) E b) hm

end
end ZilberPink.Coordinates.SpinProduct
