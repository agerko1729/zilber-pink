import ZilberPink.ProjectiveTopology
import ZilberPink.DomainBound
import ZilberPink.PeriodZero

/-!
# A curve whose periods fill its domain

Every proper subvariety has period dimension zero. If the base has
nonpositive period defect, the numerical class is empty. For the second
class, a proper closed input contains only finitely many points. When
the input is the whole base, the base itself is the greatest member.
-/

namespace ZilberPink

open TopologicalSpace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]

/-- In the topology of closed complex points. -/
def point [T1Space X] (x : X) : Subvariety X :=
  ⟨{x}, isIrreducible_singleton, isClosed_singleton⟩

theorem eq_point_of_lt_curve [T1Space X] (hfin : Order.height (whole X) < ⊤)
    (hcurve : sdim (whole X) ≤ 1) {Z : Subvariety X} (hZ : Z ≠ whole X) :
    ∃ x, Z = point x := by
  obtain ⟨x, hx⟩ := Z.isIrreducible.1
  refine ⟨x, ?_⟩
  by_contra h
  have hle : point x ≤ Z := Set.singleton_subset_iff.mpr hx
  have h₁ := sdim_strictMono hfin (lt_of_le_of_ne hle (Ne.symm h))
  have h₂ := sdim_strictMono hfin (lt_of_le_of_ne (le_whole Z) hZ)
  have h₀ : 0 ≤ sdim (point x) := Int.natCast_nonneg _
  omega

theorem finite_inside_curve [T1Space X] [NoetherianSpace X]
    (hfin : Order.height (whole X) < ⊤) (hcurve : sdim (whole X) ≤ 1)
    {A : Set X} (hA : IsClosed A) (hne : A ≠ Set.univ) : (inside A).Finite := by
  have hproper : ∀ Z ∈ inside A, Z ≠ whole X := by
    rintro _ h rfl
    exact hne (Set.univ_subset_iff.mp h)
  have hfinite : A.Finite := by
    obtain ⟨S, hS, hc, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hA
    rw [he]
    apply hS.sUnion
    intro T hT
    let Z : Subvariety X := ⟨T, hir T hT, hc T hT⟩
    have hz : Z ∈ inside A := by
      rw [he]
      exact Set.subset_sUnion_of_mem hT
    obtain ⟨x, hx⟩ := eq_point_of_lt_curve hfin hcurve (hproper Z hz)
    have heq : T = {x} := congrArg (fun z : Subvariety X => (z : Set X)) hx
    rw [heq]
    exact Set.finite_singleton _
  apply (hfinite.image point).subset
  intro Z hz
  obtain ⟨x, rfl⟩ := eq_point_of_lt_curve hfin hcurve (hproper Z hz)
  exact ⟨x, hz (Set.mem_singleton x), rfl⟩

theorem finiteLocus_of_whole_mem (hfin : Order.height (whole X) < ⊤)
    {U : Set (Subvariety X)} (hw : whole X ∈ U) : FiniteLocus U := by
  apply finiteLocus_of_finite_max hfin
  apply (Set.finite_singleton (whole X)).subset
  intro Z hz
  apply Set.mem_singleton_iff.mpr
  by_contra h
  exact hz.2 _ hw (lt_of_le_of_ne (le_whole Z) h)

namespace Coordinates
variable {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem numerical_empty_curve [T1Space X] (hs : M.Smooth)
    (hcurve : sdim (whole X) ≤ 1) (hfull : V.data.a (whole X) ≤ V.data.p (whole X)) :
    V.data.numerical = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro Z hz
  have hd : V.data.δ Z < V.data.δ (whole X) := hz.2
  have hne : Z ≠ whole X := fun h => lt_irrefl _ (h ▸ hd)
  obtain ⟨x, rfl⟩ := eq_point_of_lt_curve hs.1 hcurve hne
  have hp : V.data.p (point x) = 0 := by
    change (maxRank r (V.periodTest {x}) : ℤ) = 0
    rw [period_zero_at_point, Nat.cast_zero]
  have ha : 0 ≤ V.data.a (point x) := Int.natCast_nonneg _
  unfold Data.δ at hd
  omega

theorem conclusion_full_curve (hs : M.Smooth)
    (hcurve : sdim (whole X) ≤ 1) (hfull : V.data.a (whole X) ≤ V.data.p (whole X))
    (A : Set X) (hA : IsClosed A) : LocusConclusion V.data A := by
  letI := M.t1
  letI := M.noetherian
  have hn := numerical_empty_curve V hs hcurve hfull
  constructor
  · apply finiteLocus_of_finite_max hs.1
    rw [hn]
    exact Set.finite_empty.subset (fun _ h => h.1)
  · by_cases he : A = Set.univ
    · apply finiteLocus_of_whole_mem hs.1
      right
      refine ⟨fun Y h => (not_lt_of_ge (le_whole Y) h).elim, ?_⟩
      rw [he]
      exact Set.subset_univ _
    · apply finiteLocus_of_finite_max hs.1
      apply (finite_inside_curve hs.1 hcurve hA he).subset
      rintro Z ⟨hz | hz, _⟩
      · rw [hn] at hz
        exact hz.elim
      · exact hz.2

/-- A rank-two variation with positive period dimension on a smooth
curve needs no comparison or special-locus hypotheses. -/
theorem conclusion_rank_two_curve (W : Variation M 2) (hs : M.Smooth)
    (hcurve : sdim (whole X) ≤ 1) (hp : 0 < W.data.p (whole X))
    (A : Set X) (hA : IsClosed A) : LocusConclusion W.data A :=
  conclusion_full_curve W hs hcurve
    ((W.domain_le_one _).trans (by omega)) A hA

end Coordinates
end ZilberPink
