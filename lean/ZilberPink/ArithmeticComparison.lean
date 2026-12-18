import ZilberPink.ArithmeticClosure
import ZilberPink.ComparisonGerm
import ZilberPink.HeightCost

/-!
# Optimal subvarieties on an arithmetic input (§8.2)

The ambient projective coordinates and the variation are fixed.
A germ over the arithmetic envelope forces descent of an optimum.
Further germs along an unbounded sequence and two subpower
estimates give finiteness. Constructing these germs and proving
the size estimates remain open.
-/

namespace ZilberPink.Coordinates.Variation

open Filter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
variable {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem optimum_defined_of_germ (h : M.StableOverAlgebraics)
    (hfin : Order.height (whole X) < ⊤) {A : Set X}
    (hA : Chow.DefinedOverAlgebraics M.chow A) {Z : Subvariety X}
    (hz : Z ∈ optima V.data.e (inside A)) (q : V.ComparisonGerm Z (h.envelope Z)) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  have he : Z = h.envelope Z :=
    eq_of_rank_estimate hz (M.arithmeticClosure_minimal hA hz.1) (h.le_envelope Z)
      (ComparisonGerm.rank V q hfin)
  exact (h.envelope_eq_iff Z).mp he.symm

/-- An optimum must have a drop of at least two in orbit
dimension from any proper enlargement in the input. -/
theorem orbit_drop_of_optimum (hfin : Order.height (whole X) < ⊤)
    {A : Set X} {Z Y : Subvariety X} (hz : Z ∈ optima V.data.e (inside A))
    (hy : Y ∈ inside A) (hlt : Z < Y) : V.data.a Z + 2 ≤ V.data.a Y := by
  have he := hz.2 Y hy hlt
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y at he
  have hd := sdim_strictMono hfin hlt
  omega

/-- Test the orbit dimension only at the irreducible components
strictly containing Z. Components themselves pass vacuously. -/
def PassesComponentTest (A : Set X) (Z : Subvariety X) : Prop :=
  ∀ Y ∈ maximalMembers (inside A), Z < Y → V.data.a Z + 2 ≤ V.data.a Y

theorem componentTest_of_optimum (hfin : Order.height (whole X) < ⊤)
    {A : Set X} {Z : Subvariety X} (hz : Z ∈ optima V.data.e (inside A)) :
    V.PassesComponentTest A Z :=
  fun _ hY hlt => V.orbit_drop_of_optimum hfin hz hY.1 hlt

/-- Two applications of the rank comparison on one fixed input.
The complexity B must control the degree and normalized height
of a polynomial description. H is an auxiliary integer size.
No assertion here identifies these costs with the manuscript's
Chow and basis sizes. -/
structure ArithmeticEstimates (h : M.StableOverAlgebraics) (A : Set X)
    (B H : Subvariety X → ℕ) : Prop where
  defined : Chow.DefinedOverAlgebraics M.chow A
  height : ∃ f : ℕ → ℕ, Monotone f ∧ ∀ Z ∈ inside A,
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      (Z : Set X) ∈ Chow.heightBounded M.chow (f (B Z))
  ordinary : ∀ Z ∈ inside A, ¬ Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
    V.data.a Z + 2 ≤ V.data.a (h.envelope Z) → Nonempty (V.ComparisonGerm Z (h.envelope Z))
  precision : ∀ Z : ℕ → Subvariety X,
    (∀ i, Z i ∈ optima V.data.e (inside A) ∧
      Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
    (∀ i, i + 2 ≤ B (Z i)) →
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ ∃ L : ℕ → Subvariety X,
      let u := fun i => max (B (Z i)) (H (Z i))
      (∀ᶠ i in l, L i ∈ inside A ∧ Z i ≤ L i ∧ Nonempty (V.ComparisonGerm (Z i) (L i))) ∧
      Subpower l (B ∘ L) u ∧ (Subpower l (B ∘ Z) u → Subpower l (H ∘ Z) u)

namespace ArithmeticEstimates

variable {V} {h : M.StableOverAlgebraics} {A : Set X} {B H : Subvariety X → ℕ}
variable (e : V.ArithmeticEstimates h A B H) (hfin : Order.height (whole X) < ⊤)
include e hfin

theorem comparison : Comparison V.data.a sdim (inside A)
    {Z | Z ∈ inside A ∧ Chow.DefinedOverAlgebraics M.chow (Z : Set X)} B := by
  constructor
  · intro k
    obtain ⟨f, hf, hb⟩ := e.height
    apply ((Chow.heightBounded_finite M.chow (f k)).preimage
      (f := fun Z : Subvariety X => (Z : Set X)) SetLike.coe_injective.injOn).subset
    rintro Z ⟨⟨hz, hd⟩, hk⟩
    exact Chow.heightBounded_mono M.chow (hf hk) (hb Z hz hd)
  · intro Z hz
    by_cases ha : Chow.DefinedOverAlgebraics M.chow (Z : Set X)
    · exact ⟨Z, hz.1, ⟨hz.1, ha⟩, le_rfl, le_of_eq (add_comm _ _)⟩
    have hm : h.envelope Z ∈ inside A := M.arithmeticClosure_minimal e.defined hz.1
    have hlt : Z < h.envelope Z := lt_of_le_of_ne (h.le_envelope Z)
      (fun he => ha ((h.envelope_eq_iff Z).mp he.symm))
    obtain ⟨q⟩ := e.ordinary Z hz.1 ha (V.orbit_drop_of_optimum hfin hz hm hlt)
    exact ⟨_, hm, ⟨hm, h.envelope_defined Z⟩, h.le_envelope Z, ComparisonGerm.rank V q hfin⟩
  · intro Z hz hb
    obtain ⟨l, hl, ht, L, hL, hB, hH⟩ :=
      e.precision Z (fun i => ⟨(hz i).1, (hz i).2.2⟩) hb
    refine ⟨l, hl, ht, L, H ∘ Z, hL.mono ?_, hB, hH⟩
    rintro i ⟨hm, hle, ⟨q⟩⟩
    exact ⟨hm, hle, ComparisonGerm.rank V q hfin⟩

theorem finite : (optima V.data.e (inside A)).Finite := (e.comparison hfin).finite

theorem defined_optimum {Z : Subvariety X} (hz : Z ∈ optima V.data.e (inside A)) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) := ((e.comparison hfin).algebraic hz).2

end ArithmeticEstimates
end ZilberPink.Coordinates.Variation
