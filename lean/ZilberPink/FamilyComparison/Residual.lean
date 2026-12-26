import ZilberPink.AdjointTraceSpread
import ZilberPink.DyadicPullPartition
import ZilberPink.EllipticMotionZero
import ZilberPink.FamilyComparison.Betti
import ZilberPink.MeridianOrbitBetti
import ZilberPink.MeridianOrbitRestriction
import ZilberPink.PermutedSpinTest
import ZilberPink.RelativeLineBetti
import ZilberPink.TubeExceptionalMatch

/-!
# A remaining test for Betti inclusion

Primitive inclusion in all faithful spreads reduces to certain irreducible
moving characters of rank six or at least eight. The test is still open.
-/

/-!
## Punctured lines test primitive Betti inclusion on every faithful spread

Every punctured line admits faithful spreads. For a general smooth
model their existence here is guaranteed on a dense open
-/

namespace ZilberPink.Coordinates

open AffineLine ClosedFamily
noncomputable section

theorem AffineLine.exists_faithful_spread (P : Finset ℂ) (x : Space P) :
    Nonempty (FaithfulSpread (plane P) x) := by
  obtain ⟨w, _,⟨E⟩⟩ := TubeModel.envelope_nonempty P
  obtain ⟨D, _⟩ := E.presents.exists_faithful_comparison E.b E.generic
  have h : ∀ y : Space (E.F.X E.b).P, Nonempty (FaithfulSpread (plane (E.F.X E.b).P) y) :=
    D.exists_at
  rw [E.center] at h
  exact h x

def LineBetti : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : Space P),
    V.StableBetti (A := plane P) x

def PrimitiveBetti : Prop :=
  ∀ (A : ModelObj) (r : ℕ) (V : Variation A.M r) (z : A.X) (D : FaithfulSpread A z),
    D.HasPrimitiveInclusion V

/-- The same dense open works for all variations, including those only
defined on that open. -/
def GenericBetti : Prop :=
  ∀ A : ModelObj, ∃ U : SmoothPiece A (whole A.X),
    ∀ (r : ℕ) (V : Variation U.B.M r) (x : U.B.X), V.StableBetti x

theorem LineBetti.primitive (h : LineBetti) : PrimitiveBetti := by
  intro A r V z D
  obtain ⟨R⟩ := A.M.exists_lineRestriction A.smooth
  exact MeridianOrbit.primitive_of_line V D R
    (h R.curve.P (R.q*r) (R.variation V) (Classical.arbitrary _))

/-- Existence at a single mark suffices for the whole model. -/
theorem PrimitiveBetti.stable (h : PrimitiveBetti) {A : ModelObj} {z : A.X}
    (D : FaithfulSpread A z) {r : ℕ} (V : Variation A.M r) (x : A.X) : V.StableBetti x :=
  (D.finite_iff_stableBetti V x).mp ((D.finite_iff_primitive V).mpr (h A r V z D))

theorem lineBetti_iff_primitive : LineBetti ↔ PrimitiveBetti := by
  refine ⟨LineBetti.primitive, fun h P _ V x => ?_⟩
  obtain ⟨D⟩ := AffineLine.exists_faithful_spread P x
  exact h.stable D V x

theorem lineBetti_iff_generic : LineBetti ↔ GenericBetti := by
  constructor
  · intro h A
    obtain ⟨U, hU⟩ := A.exists_faithful_piece
    obtain ⟨D⟩ := hU (Classical.arbitrary _)
    exact ⟨U, fun _ V x => h.primitive.stable D V x⟩
  intro h P r V x
  obtain ⟨D⟩ := AffineLine.exists_faithful_spread P x
  obtain ⟨U, hU⟩ := h (plane P)
  let y : U.B.X := Classical.arbitrary _
  have hd : DenseRange U.val := dense_iff_closure_eq.mpr U.closure_range
  exact (D.finite_iff_stableBetti V x).mp
    ((D.finite_iff_dominant_betti V U.regular hd y).mpr (hU r (V.pullback U.regular) y))

end
end ZilberPink.Coordinates

/-!
## Ordinary trace omissions give Betti inclusion for the whole variation
-/

namespace ZilberPink.Coordinates.AffineLine
open PathCover ClosedFamily TubeModel Fuchsian Infinitesimal.Equations.Filtered
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {w : punctured P}

theorem stableBetti_of_omissions (h : OmitsDisks V w) (y : Space P) :
    V.StableBetti (A := plane P) y := by
  let x := ScottMotion.defaultMark P
  have hx := ScottMotion.defaultMark_algebraic P
  obtain ⟨D⟩ := exists_envelope P hx x.property
  have H : ∀ (W : Variation (model (D.F.X D.b).P) r) (t : punctured (D.F.X D.b).P),
      OmitsDisks W t → ∀ a, W.StableBetti (A := plane (D.F.X D.b).P) a := by
    intro W t ht a
    let z := (D.F.X D.b).w
    obtain ⟨E⟩ := W.exists_monodromySplit_smooth (smooth _) (mark z)
    have ho := (EllipticMotion.omits_iff_moving E).mp (ScottMotion.omitsDisks_change ht z)
    have hm := D.persistent_of_motion hx E (ho.aligns (D.arithmeticMark hx _))
    have hf := (D.F.finite_iff_verticalLift D.b W E).mpr hm.lift
    exact (MeridianOrbit.stable_of_finite D.presents D.b W hf).change_point a
  rw [D.center] at H
  exact H V w h y

end
end ZilberPink.Coordinates.AffineLine

/-!
## A restricted dyadic test for primitive Betti inclusion

The test concerns ordinary variations on always-exceptional punctured
lines. At one ordinary mark it uses automorphisms fixing every puncture
and every algebraic number
-/

namespace ZilberPink.Coordinates
open Set AffineLine ClosedFamily RiemannCover TubeModel Fuchsian ScottMotion
noncomputable section

namespace AffineLine

variable {P : Finset ℂ} {r s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s}
    {x : Space P}

theorem stableBetti_off_exceptional (hn : ¬ AlwaysExceptional P)
    (V : Variation (model P) r) (x : Space P) : V.StableBetti (A := plane P) x := by
  unfold AlwaysExceptional at hn
  push Not at hn
  obtain ⟨w, hw, D, hy⟩ := hn
  have h : ∀ (U : Variation (model (D.F.X D.b).P) r) (a : Space (D.F.X D.b).P),
      U.StableBetti (A := plane (D.F.X D.b).P) a := fun U a =>
    (D.finite_iff_stableBetti U a).mp
      (D.F.finite_hodge_on_model D.ht D.hj D.hp D.stationary (D.arithmeticMark hw) hy U)
  rw [D.center] at h
  exact h V x

theorem coefficient_moving_iff (E : V.MonodromySplit (smooth P) x) :
    (coefficientOrbit E.moving.variation (planePoint x)).Finite ↔
      (coefficientOrbit V (planePoint x)).Finite := by
  obtain ⟨D⟩ := exists_faithful_spread P x
  rw [← stableBetti_iff_coefficient_orbit _ _ x,← stableBetti_iff_coefficient_orbit _ _ x,
    ← D.finite_iff_stableBetti,← D.finite_iff_stableBetti]
  exact D.finite_moving_iff E

private theorem coefficient_sum (hw : V.weight = W.weight)
    (hv : (coefficientOrbit V (planePoint x)).Finite)
    (hh : (coefficientOrbit W (planePoint x)).Finite) :
    (coefficientOrbit (V.directSum W hw) (planePoint x)).Finite := by
  refine ((hv.prod hh).image (fun p => p.1+p.2)).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨(_, _),⟨⟨f, hf, rfl⟩,⟨f, hf, rfl⟩⟩, ?_⟩
  rw [character_sum]
  rfl

private theorem coefficient_partition (D : V.LiePartition (A := plane P) x)
    (hv : (coefficientOrbit D.first.variation (planePoint x)).Finite)
    (hw : (coefficientOrbit D.second.variation (planePoint x)).Finite) :
    (coefficientOrbit V (planePoint x)).Finite := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth (smooth P) x
  have hu := E.loopInclusion_sum (A := plane P) D.first D.second D.full
  have he := hu.equalLoopTraces_of_rank (D.ranks.trans E.rank_eq.symm)
  apply (coefficient_moving_iff E).mp
  rw [coefficientOrbit,← character_eq _ he]
  exact coefficient_sum (V := D.first.variation) (W := D.second.variation) rfl hv hw

open SpinSquare.Permuted Infinitesimal.Equations.Filtered

/-- A monodromy dimension induction common to the full and restricted orbit tests. -/
theorem of_residual_systems (w : PathCover.punctured P) (N : ℕ)
    (B : ∀ {k}, Variation (model P) k → Prop)
    (small : ∀ {k} (U : Variation (model P) k), U.monodromyDimension (ClosedFamily.mark w) ≤ 5 → B U)
    (ordinary : ∀ {k} (U : Variation (model P) k), OmitsDisks U w → B U)
    (moving : ∀ {k} (U : Variation (model P) k) (E : U.MonodromySplit (smooth P) (ClosedFamily.mark w)),
      B E.moving.variation → B U)
    (split : ∀ {k} (U : Variation (model P) k) (D : U.LiePartition (A := plane P) (ClosedFamily.mark w)),
      B D.first.variation → B D.second.variation → B U)
    (h : ∀ n ≤ N, n = 6 ∨ 8 ≤ n → ∀ W ∈ PrimitiveMotion.systems P w n, Residual W w → B W)
    (V : Variation (model P) r) (hv : V.monodromyDimension (ClosedFamily.mark w) ≤ N) : B V := by
  let z := ClosedFamily.mark w
  have H (n : ℕ) : n ≤ N → ∀ k (U : Variation (model P) k), U.monodromyDimension z = n →
      B U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn k U hu
      by_cases hs : U.monodromyDimension z ≤ 5
      · exact small U hs
      by_cases hU : U.NoProperAdjointSubspace (A := plane P) z
      · obtain ⟨E⟩ := U.exists_monodromySplit_smooth (smooth P) z
        let W := E.moving.variation
        have hj : E.s = 6 ∨ 8 ≤ E.s := by
          rw [E.rank_eq]
          have := U.monodromy_dimensions (smooth P) z
          omega
        have hW : W ∈ PrimitiveMotion.systems P w E.s :=
          ⟨moving_mem E,.inr hj, E.moving_rank_at (A := plane P) z, E.rationallyIrreducible (A := plane P) hU⟩
        apply moving U E
        by_cases ho : OmitsDisks W w
        · exact ordinary W ho
        exact h E.s ((E.rank_eq.trans hu).le.trans hn) hj W hW (residual_of_failure hW ho)
      obtain ⟨D⟩ := Variation.exists_partition hU
      have ht := D.ranks.trans hu
      have h₁ : D.s < n := by have := D.tpos; omega
      have h₂ : D.t < n := by have := D.spos; omega
      apply split U D
      · exact ih D.s h₁ (h₁.le.trans hn) _ _
          (D.first.monodromyDimension_of_split (A := plane P) D.second D.full D.disjoint)
      exact ih D.t h₂ (h₂.le.trans hn) _ _
        (D.second.monodromyDimension_of_split (A := plane P) D.first ((sup_comm _ _).trans D.full) D.disjoint.symm)
  exact H _ hv _ V rfl

/-- The dimension bound refers to the monodromy Lie algebra of the
original system. Its lattice rank may be larger. -/
theorem coefficient_of_primitive (w : PathCover.punctured P) (N : ℕ)
    (h : ∀ n ≤ N, n = 6 ∨ 8 ≤ n → ∀ W ∈ PrimitiveMotion.systems P w n,
      Residual W w → (coefficientOrbit W w).Finite)
    (V : Variation (model P) r) (hv : V.monodromyDimension (ClosedFamily.mark w) ≤ N) :
    (coefficientOrbit V w).Finite := by
  let z := ClosedFamily.mark w
  apply of_residual_systems w N (fun U => (coefficientOrbit U w).Finite) ?_ ?_ ?_ ?_ h V hv
  · exact fun U hs => (stableBetti_iff_coefficient_orbit U w z).mp (stableBetti_small U z (.inr hs) z)
  · exact fun W ho => (stableBetti_iff_coefficient_orbit W w z).mp (stableBetti_of_omissions ho z)
  · exact fun _ E => (coefficient_moving_iff E).mp
  · exact fun _ D => coefficient_partition D

end AffineLine

/-- Weight zero, rationally irreducible, full moving characters. The
rank-six test additionally requires the residual quadratic multiplier. -/
def ResidualBetti : Prop :=
  ∀ P : Finset ℂ, AlwaysExceptional P → ∀ r, r = 6 ∨ 8 ≤ r →
    ∀ V ∈ PrimitiveMotion.systems P (defaultMark P) r,
      SpinSquare.Permuted.Residual V (defaultMark P) → (coefficientOrbit V (defaultMark P)).Finite

theorem lineBetti_iff_residual : LineBetti ↔ ResidualBetti := by
  constructor
  · intro h P _ r _ V _ _
    exact (stableBetti_iff_coefficient_orbit V _ (ClosedFamily.mark (defaultMark P))).mp (h P r V _)
  intro h P r V x
  by_cases he : AlwaysExceptional P
  · apply (stableBetti_iff_coefficient_orbit V (defaultMark P) x).mpr
    exact coefficient_of_primitive (defaultMark P) _ (fun n _ => h P he n) V le_rfl
  exact stableBetti_off_exceptional he V x

theorem primitiveBetti_iff_residual : PrimitiveBetti ↔ ResidualBetti :=
  lineBetti_iff_primitive.symm.trans lineBetti_iff_residual

end
end ZilberPink.Coordinates
