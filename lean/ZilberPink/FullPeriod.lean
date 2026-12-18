import ZilberPink.PeriodDomain
import ZilberPink.FlatConclusion

/-!
# When the periods fill the domain

In any source dimension, period defect is nonnegative even on
singular subvarieties. Hence a zero ambient defect rules out
numerical atypicality. The second class of exceptions uses the
closed input, so its finiteness requires a separate argument.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem numerical_empty_of_full (h : V.data.a (whole X) ≤ V.data.p (whole X)) :
    V.data.numerical = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro Z hz
  have hZ := V.defect_nonneg Z
  have hbase : V.data.δ (whole X) ≤ 0 := sub_nonpos.mpr h
  exact (not_lt_of_ge (hbase.trans hZ)) hz.2

/-- A finite input contains only finitely many irreducible closed subsets. -/
theorem conclusion_of_full_finite (hs : M.Smooth)
    (h : V.data.a (whole X) ≤ V.data.p (whole X)) {A : Set X} (ha : A.Finite) :
    LocusConclusion V.data A := by
  have hn := numerical_empty_of_full V h
  have hf : (inside A).Finite := by
    apply Set.Finite.preimage _ ha.powerset
    exact fun _ _ _ _ he => SetLike.coe_injective he
  constructor
  · apply finiteLocus_of_finite_max hs.1
    rw [hn]
    exact Set.finite_empty.subset (fun _ h' => h'.1)
  · apply finiteLocus_of_finite_max hs.1
    apply hf.subset
    rintro Z ⟨hz | hz, _⟩
    · rw [hn] at hz
      exact hz.elim
    · exact hz.2

/-- In rank two, the numerical locus is empty in any dimension on
a base with an analytic cover. Zero period rank is handled by
constancy, independently of the size of the domain. -/
theorem numerical_empty_rank_two (W : Variation M 2) (hc : AnalyticCover M Set.univ) :
    W.data.numerical = ∅ := by
  have hp : 0 ≤ W.data.p (whole X) := Int.natCast_nonneg _
  rcases eq_or_lt_of_le hp with he | he
  · apply Set.eq_empty_of_forall_notMem
    intro Z hz
    have hd : W.data.δ Z < W.data.δ (whole X) := hz.2
    have hne : Z ≠ whole X := fun h => lt_irrefl _ (h ▸ hd)
    exact hz.1 (whole X) (lt_of_le_of_ne (le_whole Z) hne)
      (W.group_eq_of_period_zero (Y := whole X) hc he.symm (le_whole Z)).symm
  · exact numerical_empty_of_full W ((W.domain_le_one _).trans (by omega))

end ZilberPink.Coordinates
