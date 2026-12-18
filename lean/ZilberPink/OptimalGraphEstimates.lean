import ZilberPink.GraphFiniteness

/-!
# Graph and size estimates on optimal subvarieties

Both comparisons concern optima of the arithmetic input. The costs
are functions on all subvarieties, so we can evaluate the first one
on a proposed enlargement before applying optimality.
-/

namespace ZilberPink.Coordinates.Variation

open Filter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r)

/-- The ordinary comparison tests nonarithmetic optima. The
finite-precision comparison and both subpower estimates test
sequences of arithmetic optima of growing cost. -/
structure OptimalGraphEstimates (h : M.StableOverAlgebraics) (A : Set X)
    (B H : Subvariety X → ℕ) : Prop where
  defined : Chow.DefinedOverAlgebraics M.chow A
  height : ∃ f : ℕ → ℕ, Monotone f ∧ ∀ Z ∈ optima V.data.e (inside A),
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      (Z : Set X) ∈ Chow.heightBounded M.chow (f (B Z))
  ordinary : ∀ Z ∈ optima V.data.e (inside A), ¬ Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
    ∃ q : V.MarkedGraph (h.envelope Z), q.OrdinaryInput Z
  precision : ∀ Z : ℕ → Subvariety X,
    (∀ i, Z i ∈ optima V.data.e (inside A) ∧ Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
    (∀ i, i + 2 ≤ B (Z i)) →
    ∃ (L : Ultrafilter ℕ) (g : ℝ) (Y : ℕ → Subvariety X),
      let u := fun i => max (B (Z i)) (H (Z i))
      (L : Filter ℕ) ≤ atTop ∧ 0 ≤ g ∧
      (∀ᶠ i in (L : Filter ℕ), Y i ∈ inside A ∧ Z i ≤ Y i ∧
        Chow.DefinedOverAlgebraics M.chow (Y i : Set X)) ∧
      Nonempty (V.PrecisionInput L u g Z Y) ∧
      Subpower L (B ∘ Y) u ∧ (Subpower L (B ∘ Z) u → Subpower L (H ∘ Z) u)

variable {V} {h : M.StableOverAlgebraics} {A : Set X} {B H : Subvariety X → ℕ}

theorem GraphEstimates.optimal (e : V.GraphEstimates h A B H) :
    V.OptimalGraphEstimates h A B H := by
  have hf := M.height_lt_top (whole X)
  obtain ⟨f, hm, hb⟩ := e.height
  refine ⟨e.defined, ⟨f, hm, fun Z hz => hb Z hz.1⟩, ?_, ?_⟩
  · intro Z hz hn
    have hy : h.envelope Z ∈ inside A := M.arithmeticClosure_minimal e.defined hz.1
    have hlt := lt_of_le_of_ne (h.le_envelope Z)
      (fun he => hn ((h.envelope_eq_iff Z).mp he.symm))
    exact e.ordinary Z hz.1 hn (V.orbit_drop_of_optimum hf hz hy hlt)
  · intro Z hz
    exact e.precision Z (fun i => ⟨(hz i).1.1, (hz i).2⟩)
      (fun i => V.componentTest_of_optimum hf (hz i).1)

namespace OptimalGraphEstimates

variable (e : V.OptimalGraphEstimates h A B H) (hs : M.Smooth)
include e hs

theorem defined_optimum {Z : Subvariety X} (hz : Z ∈ optima V.data.e (inside A)) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  by_contra hn
  obtain ⟨q, hq⟩ := e.ordinary Z hz hn
  obtain ⟨c⟩ := q.ordinary hs.2 h hq
  exact hn (V.optimum_defined_of_germ h hs.1 e.defined hz c)

theorem comparison : Comparison V.data.a sdim (inside A)
    {Z | Z ∈ optima V.data.e (inside A) ∧ Chow.DefinedOverAlgebraics M.chow (Z : Set X)} B := by
  constructor
  · intro k
    obtain ⟨f, hf, hb⟩ := e.height
    apply ((Chow.heightBounded_finite M.chow (f k)).preimage
      (f := fun Z : Subvariety X => (Z : Set X)) SetLike.coe_injective.injOn).subset
    rintro Z ⟨⟨hz, hd⟩, hk⟩
    exact Chow.heightBounded_mono M.chow (hf hk) (hb Z hz hd)
  · intro Z hz
    exact ⟨Z, hz.1, ⟨hz, e.defined_optimum hs hz⟩, le_rfl, le_of_eq (add_comm _ _)⟩
  · intro Z hz hb
    obtain ⟨L, g, Y, hl, hg, hy, ⟨q⟩, hc, hH⟩ := e.precision Z (fun i => (hz i).2) hb
    have hu : Tendsto (fun i => max (B (Z i)) (H (Z i))) (L : Filter ℕ) atTop := by
      apply tendsto_atTop.mpr
      intro t
      filter_upwards [(eventually_ge_atTop t).filter_mono hl] with i hi
      exact (hi.trans ((Nat.le_add_right i 2).trans (hb i))).trans (le_max_left _ _)
    refine ⟨L, inferInstance, hl, Y, H ∘ Z, ?_, hc, hH⟩
    filter_upwards [hy, q.comparison ⟨hg, hu⟩] with i hi hq
    obtain ⟨c⟩ := hq
    exact ⟨hi.1, hi.2.1, ComparisonGerm.rank V c hs.1⟩

theorem finite_defined : (optima V.data.e (inside A)).Finite ∧
    ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) :=
  ⟨(e.comparison hs).finite, fun _ hz => e.defined_optimum hs hz⟩

end OptimalGraphEstimates

/-- Once finiteness and descent are known, both graph tests
are vacuous and the height bound can be constant. This converse
does not construct comparison graphs. -/
theorem optimalGraphEstimates_iff (hs : M.Smooth) (hA : Chow.DefinedOverAlgebraics M.chow A) :
    V.OptimalGraphEstimates h A B H ↔ (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  constructor
  · exact fun e => e.finite_defined hs
  · rintro ⟨hf, hd⟩
    obtain ⟨k, hk⟩ := (hf.image fun Z : Subvariety X => Chow.heightCost M.chow (Z : Set X)).bddAbove
    obtain ⟨b, hb⟩ := (hf.image B).bddAbove
    refine ⟨hA, ⟨fun _ => k, monotone_const, ?_⟩, ?_, ?_⟩
    · intro Z hz ha
      have hp := M.coordinates_pos (Classical.arbitrary X)
      exact (Chow.heightCost_le_iff _ (Chow.described_of_definedOverAlgebraics hp ha) _).mp
        (hk ⟨Z, hz, rfl⟩)
    · exact fun Z hz hn => (hn (hd Z hz)).elim
    · intro Z hz hc
      have hle : B (Z b) ≤ b := hb ⟨Z b, (hz b).1, rfl⟩
      have hge := hc b
      omega

end ZilberPink.Coordinates.Variation
