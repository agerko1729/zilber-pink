import ZilberPink.Period

/-!
# The geometric problem and its conditional reduction

`StrongFiniteness` is a proposition. There is no declaration asserting
it for general variations. We ask for the conclusion with any closed
input in the second test. This allows specialization to the inverse
image of the singular locus once its algebraicity is known.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- Coordinate target with an arbitrary closed input for the second
class. This strengthened version avoids altering the period quotient. -/
def StrongFiniteness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n), M.Smooth →
    ∀ (r : ℕ) (V : Variation M r) (A : Set X), IsClosed A → LocusConclusion V.data A

/-- Three geometric obligations. The group equality test is for nested
subvarieties. The other two estimates are the local inequalities in Lemma 9.2. -/
structure Geometry : Prop where
  same : ∀ {Z Y : Subvariety X}, Z ≤ Y → V.data.g Z = V.data.g Y → V.data.a Z = V.data.a Y
  fiber : ∀ {Z Y : Subvariety X}, Z ∈ V.data.special → Z ≤ Y →
    sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z
  codim : ∀ {Z Y : Subvariety X}, Z ∈ V.data.special → Z ≤ Y →
    sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z

theorem bounds (hs : M.Smooth) (h : Geometry V) : V.data.Bounds where
  dim_le Z := (sdim_strictMono hs.1).monotone (le_whole Z)
  dim_lt := sdim_strictMono hs.1
  period_mono := V.period_mono
  domain_eq := h.same
  fiber_le := h.fiber
  codim_le := h.codim

/-- The final deduction of §9, with the two finiteness inputs visible. -/
theorem conclusion_of_two_inputs (hs : M.Smooth) (h : Geometry V) (A : Set X)
    (hS : (optima V.data.e Set.univ).Finite)
    (hA : (optima V.data.e (inside A)).Finite) :
    LocusConclusion V.data A :=
  locusConclusion_of_optima hs.1 (bounds V hs h) A hS hA

/-- A pointwise constant point-group rank suffices without any
arithmetic or dimension-comparison hypotheses. -/
theorem conclusion_of_constant_point_tests (hs : M.Smooth)
    (he : ∀ x y k, independentMod k (lie (pointGroup V.weight V.label (V.H x x))) {0} →
      independentMod k (lie (pointGroup V.weight V.label (V.H y y))) {0})
    (A : Set X) : LocusConclusion V.data A := by
  apply locusConclusion_of_constant_group hs.1 _ A
  intro Z
  apply le_antisymm (V.group_mono (le_whole Z))
  apply maxRank_mono
  rintro k ⟨x, _, ht⟩
  obtain ⟨y, hy⟩ := Z.isIrreducible.1
  exact ⟨y, hy, he x y k ht⟩

/-- The conclusion for a constant splitting in the chosen markings. -/
theorem conclusion_of_constant_frames (hs : M.Smooth)
    (he : ∀ x y, V.H x x = V.H y y) (A : Set X) : LocusConclusion V.data A := by
  apply conclusion_of_constant_point_tests V hs _ A
  intro x y k ht
  rwa [he x y] at ht

/-- The preimage test once an algebraic period image has been supplied.
Continuity is for the Zariski topologies. -/
theorem conclusion_of_closed_preimage {Y : Type*} [TopologicalSpace Y]
    (h : StrongFiniteness) (hs : M.Smooth) (f : X → Y) (hf : Continuous f)
    (sing : Set Y) (hc : IsClosed sing) :
    LocusConclusion V.data (f ⁻¹' sing) :=
  h X n M hs r V _ (hc.preimage hf)

end ZilberPink.Coordinates
