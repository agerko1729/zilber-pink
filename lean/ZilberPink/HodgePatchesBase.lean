import ZilberPink.HodgeExceptionCount

/-!
# Compact projected patches and the two changes of parameter
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

namespace ProjectionPatches

variable {A K T : Set (Vec q)} {u y z : Vec q}

/-- Algebraic *coordinates* on the projection admit approximating
lifts into A. At an algebraic *tuple* the quantitative estimate
can instead be transported to the full arithmetic closure. -/
structure Piece (A K : Set (Vec q)) : Prop where
  compact : IsCompact K
  inside : K ⊆ A
  graph : ∃ (k : ℕ) (s : Fin k → Fin q), InjOn (select s) K ∧
    ∀ z ∈ K, ∃ᶠ y in 𝓝 z, y ∈ A ∧ ∀ i, IsAlgebraic ℚ (y (s i))
  transfer : ∃ u ∈ A, K ⊆ parameterClosure u ∧ ∀ z ∈ K, (∀ i, IsAlgebraic ℚ (z i)) →
    ∃ᶠ y in 𝓝 z, y ∈ A ∧ Separation.SeparatedOn (parameterClosure u) y

def Covered (A T : Set (Vec q)) :=
  ∃ U : Set (Set (Vec q)), U.Countable ∧ (∀ K ∈ U, Piece A K) ∧ T ⊆ ⋃₀ U

theorem Covered.mono (h : Covered A T) (ht : K ⊆ T) : Covered A K := by
  obtain ⟨U,hc,h,g⟩ := h
  exact ⟨U,hc,h,ht.trans g⟩

theorem Piece.covered (h : Piece A K) : Covered A K := by
  refine ⟨{K},countable_singleton _,?_,?_⟩
  · rintro _ rfl;exact h
  exact subset_sUnion_of_mem (mem_singleton _)

theorem Covered.union {I : Type} [Countable I] {f : I → Set (Vec q)} (h : ∀ i, Covered A (f i)) :
    Covered A (⋃ i, f i) := by
  choose U hU hp ht using h
  refine ⟨⋃ i, U i,countable_iUnion hU,?_,?_⟩
  · intro K hK
    obtain ⟨i,hK⟩ := mem_iUnion.mp hK
    exact hp i K hK
  intro t h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨K,hK,ht⟩ := ht i hi
  exact ⟨K,mem_iUnion_of_mem i hK,ht⟩

/-- Local isolation in the *whole* locus on an arithmetic coordinate
fiber forces the remaining coordinates to be algebraic. -/
def SliceIsolation (A : Set (Vec q)) :=
  ∀ u ∈ A, ∀ (k : ℕ) (s : Fin k → Fin q), (∀ i, IsAlgebraic ℚ (u (s i))) →
    (∀ᶠ y in 𝓝 u, y ∈ A → select s y = select s u → y = u) → ∀ i, IsAlgebraic ℚ (u i)

/-- Every relative neighborhood is Zariski dense over the algebraic
numbers in T. It suffices to test closures of points of A. -/
def LocallyDense (A T : Set (Vec q)) :=
  ∀ u ∈ A, ∀ y ∈ A, (∀ᶠ z in 𝓝 y, z ∈ A → z ∈ parameterClosure u) → parameterClosure u = T

end ProjectionPatches

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
