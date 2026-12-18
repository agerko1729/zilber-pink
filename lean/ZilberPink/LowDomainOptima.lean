import ZilberPink.ArithmeticClosure
import ZilberPink.LowRank
import ZilberPink.ProjectiveDimension
import ZilberPink.SpecialComponent

/-!
# Optimal subvarieties for domains of dimension at most one

Under strict inclusion the source dimension increases by at least
one, while the domain dimension increases by at most one. Thus
the defect used for optimality is antitone. For a closed input
the optima are precisely its finitely many irreducible components.
The passage to the coordinate atypical loci uses the separate
geometric inequalities.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- No smoothness or analytic cover is needed for this defect bound. -/
theorem e_antitone_of_domain_le_one
    (ha : V.data.a (whole X) ≤ 1) : Antitone V.data.e := by
  intro Z Y h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hd := sdim_strictMono (M.height_lt_top (whole X)) hlt
  have hy := (V.domain_mono (le_whole Y)).trans ha
  have hz : 0 ≤ V.data.a Z := Int.natCast_nonneg _
  change V.data.a Y - sdim Y ≤ V.data.a Z - sdim Z
  omega

/-- This equality holds even for inputs that are not closed. -/
theorem optima_eq_maximalMembers_of_domain_le_one
    (ha : V.data.a (whole X) ≤ 1) (A : Set X) :
    optima V.data.e (inside A) = maximalMembers (inside A) := by
  ext Z
  constructor
  · rintro ⟨hz, ho⟩
    exact ⟨hz, fun Y hy h => (V.e_antitone_of_domain_le_one ha h.le).not_gt (ho Y hy h)⟩
  · rintro ⟨hz, hm⟩
    exact ⟨hz, fun Y hy h => (hm Y hy h).elim⟩

theorem finite_optima_of_domain_le_one
    (ha : V.data.a (whole X) ≤ 1) {A : Set X} (hA : IsClosed A) :
    (optima V.data.e (inside A)).Finite := by
  letI := M.noetherian
  rw [V.optima_eq_maximalMembers_of_domain_le_one ha]
  exact finite_maximalMembers_inside hA

theorem optima_eq_maximalMembers_low_rank
    (hr : r ≤ 3) (A : Set X) :
    optima V.data.e (inside A) = maximalMembers (inside A) :=
  V.optima_eq_maximalMembers_of_domain_le_one (V.domain_le_one_low_rank hr _) A

theorem finite_optima_low_rank
    (hr : r ≤ 3) {A : Set X} (hA : IsClosed A) :
    (optima V.data.e (inside A)).Finite :=
  V.finite_optima_of_domain_le_one (V.domain_le_one_low_rank hr _) hA

/-- On an arithmetic input the optima are themselves arithmetic.
This case of §8.2 requires no comparison data. -/
theorem finite_defined_of_domain_le_one (hM : M.StableOverAlgebraics)
    (ha : V.data.a (whole X) ≤ 1) {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  obtain ⟨x, _⟩ := (whole X).isIrreducible.nonempty
  have hc := M.isClosed_of_described (Chow.described_of_definedOverAlgebraics
    (M.coordinates_pos x) hA)
  refine ⟨V.finite_optima_of_domain_le_one ha hc, ?_⟩
  rw [V.optima_eq_maximalMembers_of_domain_le_one ha]
  exact fun _ hz => hM.component_defined hc hA hz

theorem finite_defined_low_rank (hM : M.StableOverAlgebraics)
    (hr : r ≤ 3) {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) :=
  V.finite_defined_of_domain_le_one hM (V.domain_le_one_low_rank hr _) hA

/-- The coordinate conclusion additionally uses the geometric
comparison hypotheses on a smooth base. -/
theorem conclusion_of_geometry_domain_le_one (hs : M.Smooth) (hg : Geometry V)
    (ha : V.data.a (whole X) ≤ 1) {A : Set X} (hA : IsClosed A) :
    LocusConclusion V.data A := by
  have hu : inside (Set.univ : Set X) = Set.univ := Set.eq_univ_of_forall fun _ => Set.subset_univ _
  exact conclusion_of_two_inputs V hs hg A
    (hu ▸ V.finite_optima_of_domain_le_one ha isClosed_univ)
    (V.finite_optima_of_domain_le_one ha hA)

theorem conclusion_of_geometry_low_rank (hs : M.Smooth) (hg : Geometry V)
    (hr : r ≤ 3) {A : Set X} (hA : IsClosed A) : LocusConclusion V.data A :=
  V.conclusion_of_geometry_domain_le_one hs hg (V.domain_le_one_low_rank hr _) hA

end ZilberPink.Coordinates.Variation
