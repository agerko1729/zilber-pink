import ZilberPink.ComparisonInputs

/-!
# Optimality when orbit dimensions vary by at most one

Orbit dimensions can be large. Only their differences matter for
the defect of nested subvarieties. For a reducible closed input
the bound can be imposed separately on its irreducible components.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {A B : Set X} {k : ℤ}

/-- Any two pointwise orbit dimensions in the input differ by at most k. -/
def OrbitSpreadLE (A : Set X) (k : ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, V.pointOrbitRank x - V.pointOrbitRank y ≤ k

/-- The bound need only hold on each maximal irreducible closed subset. -/
def ComponentOrbitSpreadLE (A : Set X) (k : ℤ) : Prop :=
  ∀ Y ∈ maximalMembers (inside A), V.OrbitSpreadLE (Y : Set X) k

variable {V}

theorem OrbitSpreadLE.mono (h : V.OrbitSpreadLE A k) (hBA : B ⊆ A) : V.OrbitSpreadLE B k :=
  fun x hx y hy => h x (hBA hx) y (hBA hy)

theorem OrbitSpreadLE.components (h : V.OrbitSpreadLE A k) : V.ComponentOrbitSpreadLE A k :=
  fun _ hY => h.mono hY.1

variable [IrreducibleSpace X] (V)

theorem orbitSpreadLE_iff (Y : Subvariety X) :
    V.OrbitSpreadLE (Y : Set X) k ↔ ∀ x ∈ (Y : Set X), V.data.a Y - V.pointOrbitRank x ≤ k := by
  obtain ⟨⟨y, hy, he⟩, hb⟩ := V.domain_isGreatest Y
  constructor
  · intro h x hx
    rw [← he]
    exact h y hy x hx
  · intro h x hx z hz
    exact (sub_le_sub_right (hb ⟨x, hx, rfl⟩) _).trans (h z hz)

theorem orbitSpreadLE_of_domain_le {Y : Subvariety X} (h : V.data.a Y ≤ k) :
    V.OrbitSpreadLE (Y : Set X) k := by
  apply (V.orbitSpreadLE_iff Y).mpr
  intro x _
  have hx : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
  omega

/-- The spread bound holds on nested subvarieties even when
the input has several components. -/
theorem orbit_gap_le_of_componentSpread (h : V.ComponentOrbitSpreadLE A k)
    {Z Y : Subvariety X} (hY : Y ∈ inside A) (hle : Z ≤ Y) :
    V.data.a Y - V.data.a Z ≤ k := by
  have inc := sdim_strictMono (M.height_lt_top (whole X))
  obtain ⟨C, hC, hYC⟩ := exists_maximal_above sdim (inside A) (sdim (whole X))
    (fun Y _ => inc.monotone (le_whole Y)) (fun _ _ _ _ hp => inc hp) hY
  obtain ⟨y, hy, hey⟩ := (V.domain_isGreatest Y).1
  obtain ⟨z, hz, hez⟩ := (V.domain_isGreatest Z).1
  rw [← hey, ← hez]
  exact h C hC y (hYC hy) z (hYC (hle hz))

/-- On nested subvarieties source dimension strictly increases, while
the maximal orbit dimension increases by at most one. -/
theorem e_antitoneOn_of_componentOrbitSpread (h : V.ComponentOrbitSpreadLE A 1) :
    AntitoneOn V.data.e (inside A) := by
  intro Z _ Y hY hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  have ha := V.orbit_gap_le_of_componentSpread h hY hlt.le
  have hd := sdim_strictMono (M.height_lt_top (whole X)) hlt
  change V.data.a Y - sdim Y ≤ V.data.a Z - sdim Z
  omega

theorem optima_eq_maximalMembers_of_componentOrbitSpread (h : V.ComponentOrbitSpreadLE A 1) :
    optima V.data.e (inside A) = maximalMembers (inside A) := by
  ext Z
  constructor
  · rintro ⟨hZ, ho⟩
    exact ⟨hZ, fun Y hY hlt =>
      (V.e_antitoneOn_of_componentOrbitSpread h hZ hY hlt.le).not_gt (ho Y hY hlt)⟩
  · rintro ⟨hZ, hm⟩
    exact ⟨hZ, fun Y hY hlt => (hm Y hY hlt).elim⟩

theorem finite_optima_of_componentOrbitSpread (h : V.ComponentOrbitSpreadLE A 1) (hA : IsClosed A) :
    (optima V.data.e (inside A)).Finite := by
  letI := M.noetherian
  rw [V.optima_eq_maximalMembers_of_componentOrbitSpread h]
  exact finite_maximalMembers_inside hA

theorem finite_defined_of_componentOrbitSpread (hM : M.StableOverAlgebraics)
    (h : V.ComponentOrbitSpreadLE A 1) (hA : Chow.DefinedOverAlgebraics M.chow A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  obtain ⟨x, _⟩ := (whole X).isIrreducible.nonempty
  have hc := M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (M.coordinates_pos x) hA)
  refine ⟨V.finite_optima_of_componentOrbitSpread h hc, ?_⟩
  rw [V.optima_eq_maximalMembers_of_componentOrbitSpread h]
  exact fun _ hz => hM.component_defined hc hA hz

/-- Finiteness on the whole base can be supplied independently of
the orbit dimension bounds on the components of the closed input. -/
theorem imageConclusion_of_componentOrbitSpread (hs : M.Smooth) (ht : V.ClosedTransported)
    (hS : (optima V.data.e Set.univ).Finite) (h : V.ComponentOrbitSpreadLE A 1)
    (z : X) (hA : IsClosed A) : V.ImageLocusConclusion z A :=
  V.imageConclusion_of_finite_optima hs ht z A hS (V.finite_optima_of_componentOrbitSpread h hA)

/-- With a global spread of at most one, no arithmetic input is needed. -/
theorem imageConclusion_of_orbitSpread (hs : M.Smooth) (ht : V.ClosedTransported)
    (h : V.OrbitSpreadLE Set.univ 1) (z : X) (hA : IsClosed A) : V.ImageLocusConclusion z A := by
  have hu : inside (Set.univ : Set X) = Set.univ := Set.eq_univ_of_forall fun _ => Set.subset_univ _
  exact V.imageConclusion_of_componentOrbitSpread hs ht
    (hu ▸ V.finite_optima_of_componentOrbitSpread h.components isClosed_univ)
    (h.mono (subset_univ A)).components z hA

/-- The strict numerical class is empty in the global case. -/
theorem imageNumerical_eq_empty_of_orbitSpread (hs : M.Smooth) (ht : V.ClosedTransported)
    (h : V.OrbitSpreadLE Set.univ 1) (z : X) : V.imageNumerical z = ∅ := by
  rw [V.imageNumerical_eq_smooth hs z]
  apply subset_empty_iff.mp
  rintro Z ⟨hZ, hlt⟩
  have hf := (V.geometry_of_closed hs ht).fiber hZ (le_whole Z)
  have he := V.e_antitoneOn_of_componentOrbitSpread h.components
    (subset_univ (Z : Set X)) (subset_univ (whole X : Set X)) (le_whole Z)
  change V.data.a (whole X) - sdim (whole X) ≤ V.data.a Z - sdim Z at he
  change V.data.a Z - V.data.p Z < V.data.a (whole X) - V.data.p (whole X) at hlt
  omega

end ZilberPink.Coordinates.Variation
