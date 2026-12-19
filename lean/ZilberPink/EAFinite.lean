import ZilberPink.EASplit
import ZilberPink.EALow
import ZilberPink.FMEquivalence
import ZilberPink.EARealization

/-!
# Finiteness after separating the fixed part

Small moving orbit dimension needs no arithmetic input.
Otherwise the arithmetic hypothesis concerns only a stable
variation realizing the moving part on a cover.
-/

namespace ZilberPink.Coordinates.Variation.DerivedSplit

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {x : X}
    (D : V.DerivedSplit hs x)

theorem fixed_finite_monodromy (z : X) :
    (D.fixed.variation.monodromyGroup z : Set (RationalChange D.t)).Finite :=
  D.fixed.variation.finite_monodromy_of_period_zero hs D.zero z

theorem reduced_compact (hk : M.ClassicallyCompact) {s : ℕ} (E : IntegralEmbedding D.s s)
    (H : D.moving.variation.Subsystem E) (z : X)
    (hf : (H.variation.monodromyGroup z : Set (RationalChange s)).Finite) : s = 0 :=
  D.reduced s E H ((H.variation.period_zero_iff_finite_monodromy hs hk z).mpr hf)

theorem spread {k : ℤ} (h : D.moving.variation.data.a (whole X) ≤ k) : V.OrbitSpreadLE univ k := by
  letI := M.t1
  have he (y : X) : D.joint.V.pointOrbitRank y = V.pointOrbitRank y := by
    simpa only [domain_point] using D.orbit (point y)
  have hk : D.joint.V.OrbitSpreadLE univ k :=
    D.moving.variation.spread_of_constant_summand D.fixed.variation rfl hs D.zero h
  intro y hy z hz
  rw [← he y, ← he z]
  exact hk y hy z hz

theorem small {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (h : D.moving.variation.data.a (whole X) ≤ 1) :
    V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ ∧
      (V.DomainLevel hs z Γ → M.ClassicallyCompact → V.ChosenConclusion hΓ (V.hodgeSingular hΓ)) := by
  have ha := D.spread h
  refine ⟨V.finiteOptima_of_orbitSpread ha, ?_, fun hl hk => V.domainConclusion_compact_of_spread hs hΓ hl hk ha⟩
  rw [V.chosenImageNumerical_eq, V.imageNumerical_empty_of_spread hs ha]

theorem finite_of_realization (R : D.moving.weighted.MovingRealization) (h : R.B.ArithmeticJointFinite R.W) :
    V.FiniteOptima :=
  D.finiteOptima_iff.mp (R.finiteOptima_plus hs h D.fixed.weighted D.zero)

/-- The existence and arithmetic estimate are needed only
for the moving summand, and only outside the small cases. -/
def ArithmeticMoving : Prop :=
  4 ≤ D.s → 0 < D.moving.variation.data.p (whole X) → 2 ≤ D.moving.variation.data.a (whole X) →
    ∃ R : D.moving.weighted.MovingRealization, R.B.ArithmeticJointFinite R.W

theorem finiteOptima (h : D.ArithmeticMoving) : V.FiniteOptima := by
  by_cases ha : D.moving.variation.data.a (whole X) ≤ 1
  · exact V.finiteOptima_of_orbitSpread (D.spread ha)
  have hr : 4 ≤ D.s := by
    by_contra! hn
    exact ha (D.moving.variation.domain_le_one_low_rank (by omega) _)
  have hp : 0 < D.moving.variation.data.p (whole X) := by
    have hn : 0 ≤ D.moving.variation.data.p (whole X) := Int.natCast_nonneg _
    by_contra! he
    have := D.moving_eq_zero (le_antisymm he hn)
    omega
  obtain ⟨R, hf⟩ := h hr hp (by omega)
  exact D.finite_of_realization R hf

end ZilberPink.Coordinates.Variation.DerivedSplit
