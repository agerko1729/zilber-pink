import ZilberPink.FullPeriod
import ZilberPink.RankThreeFlag

/-!
# Finiteness when the domain has dimension at most one

Positive period dimension then fills the domain. At period
dimension zero a connected analytic cover gives constancy of
the point-group dimension. Either case rules out numerical
atypicality. On a smooth curve both finiteness conclusions follow
for every closed input. Ranks at most three satisfy the domain
bound, and punctured affine lines have the required cover.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem Variation.domain_le_one_low_rank (hr : r ≤ 3) (Z : Subvariety X) :
    V.data.a Z ≤ 1 := by
  rcases (show r ≤ 1 ∨ r = 2 ∨ r = 3 by omega) with h | rfl | rfl
  · classical
    apply Int.ofNat_le.mpr
    change maxRank r (V.domainTest (Z : Set X)) ≤ 1
    exact (Nat.findGreatest_le _).trans (Nat.mul_le_mul h h)
  · exact V.domain_le_one Z
  · exact V.domain_le_one_three Z

private theorem full_or_covered_zero (ha : V.data.a (whole X) ≤ 1)
    (hp : 0 < V.data.p (whole X) ∨ AnalyticCover M Set.univ) :
    V.data.a (whole X) ≤ V.data.p (whole X) ∨
      (V.data.p (whole X) = 0 ∧ AnalyticCover M Set.univ) := by
  have hn : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  by_cases h : V.data.p (whole X) = 0
  · exact Or.inr ⟨h, hp.resolve_left (by omega)⟩
  · exact Or.inl (by omega)

/-- The numerical class is empty in every source dimension. -/
theorem numerical_empty_of_domain_le_one (ha : V.data.a (whole X) ≤ 1)
    (hp : 0 < V.data.p (whole X) ∨ AnalyticCover M Set.univ) :
    V.data.numerical = ∅ := by
  rcases full_or_covered_zero V ha hp with h | ⟨hz, hc⟩
  · exact numerical_empty_of_full V h
  · apply Set.eq_empty_of_forall_notMem
    intro Z hZ
    have hd : V.data.δ Z < V.data.δ (whole X) := hZ.2
    have hne : Z ≠ whole X := fun he => lt_irrefl _ (he ▸ hd)
    exact hZ.1 (whole X) (lt_of_le_of_ne (le_whole Z) hne)
      (V.group_eq_of_period_zero (Y := whole X) hc hz (le_whole Z)).symm

/-- In source dimension at most one, the conclusion includes the
atypical locus associated to any closed input. -/
theorem conclusion_curve_of_domain_le_one (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (ha : V.data.a (whole X) ≤ 1) (hp : 0 < V.data.p (whole X) ∨ AnalyticCover M Set.univ)
    (A : Set X) (hA : IsClosed A) : LocusConclusion V.data A := by
  rcases full_or_covered_zero V ha hp with h | ⟨hz, hc⟩
  · exact conclusion_full_curve V hs hd h A hA
  · exact conclusion_period_zero V hs hc hz A

theorem numerical_empty_low_rank (hr : r ≤ 3)
    (hp : 0 < V.data.p (whole X) ∨ AnalyticCover M Set.univ) :
    V.data.numerical = ∅ :=
  numerical_empty_of_domain_le_one V (V.domain_le_one_low_rank hr _) hp

theorem conclusion_low_rank_curve (hr : r ≤ 3) (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hp : 0 < V.data.p (whole X) ∨ AnalyticCover M Set.univ) (A : Set X) (hA : IsClosed A) :
    LocusConclusion V.data A :=
  conclusion_curve_of_domain_le_one V hs hd (V.domain_le_one_low_rank hr _) hp A hA

namespace AffineLine

variable (F : Finset ℂ) (W : Variation (model F) r)

theorem numerical_empty_low_rank (hr : r ≤ 3) : W.data.numerical = ∅ :=
  Coordinates.numerical_empty_low_rank W hr (Or.inr (analyticCover F (whole _)))

theorem conclusion_of_domain_le_one (ha : W.data.a (whole (Space F)) ≤ 1)
    (A : Set (Space F)) (hA : IsClosed A) : LocusConclusion W.data A :=
  conclusion_curve_of_domain_le_one W (smooth F) (sdim_whole F).le ha
    (Or.inr (analyticCover F (whole _))) A hA

/-- Both finiteness conclusions for every variation of rank at most
three on the complex affine line with finitely many punctures. -/
theorem conclusion_low_rank (hr : r ≤ 3) (A : Set (Space F)) (hA : IsClosed A) :
    LocusConclusion W.data A :=
  conclusion_of_domain_le_one F W (W.domain_le_one_low_rank hr _) A hA

end AffineLine
end ZilberPink.Coordinates
