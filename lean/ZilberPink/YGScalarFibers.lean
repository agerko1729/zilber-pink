import ZilberPink.YGLowFibers
import ZilberPink.YWSize

/-!
# From scalar-energy bounds to low-fiber counts

The scalar energy of a representation is a relaxation.
Its upper bound in terms of the energy on the parameter
cover is a separate input.
-/

namespace ZilberPink.Energy.Cut.PuncturedLine

open Set Hermitian

variable {F Ω Y : Type*} [Group F] [TopologicalSpace Y] [PreconnectedSpace Y]
  {X : FlatCover F Y} {P : Finset ℂ} {p : Y} {t : ℝ} (H : PuncturedLine X P p t)
  {r m d : ℕ} {E : ℝ}

include H

theorem injective_reduced_labels {S : Set Ω} (label : S → Fin d) (tr : S → F → ℤ)
    (ht : ∀ x, tr x ∈ scalarCharacters X P t r E)
    (hi : ∀ x y, label x = label y → tr x = tr y → x = y)
    (hc : ∀ x y, label x = label y → ∀ g, Int.ModEq (2^m) (tr x g) (tr y g))
    (hm : shortBound r P.card t E < ((m:ℝ)-1)*Real.log 2) : Function.Injective label :=
  fun x y h => hi x y h (H.low_energy_unique (ht x) (ht y) (hc x y h) hm)

theorem count_lowFiber [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ} {K : ℝ} {z : ℂ}
    (label : A.lowFiber e (2*K) z → Fin d) (tr : A.lowFiber e (2*K) z → F → ℤ)
    (ht : ∀ x, tr x ∈ scalarCharacters X P t r E)
    (hi : ∀ x y, label x = label y → tr x = tr y → x = y)
    (hc : ∀ x y, label x = label y → ∀ g, Int.ModEq (2^m) (tr x g) (tr y g))
    (hm : shortBound r P.card t E < ((m:ℝ)-1)*Real.log 2) :
    (A.lowFiber e (2*K) z).Finite ∧ (A.lowFiber e (2*K) z).ncard ≤ d := by
  have hh := H.injective_reduced_labels label tr ht hi hc hm
  letI := Finite.of_injective label hh
  exact ⟨Set.toFinite _,by simpa using Nat.card_le_card_of_injective label hh⟩

end ZilberPink.Energy.Cut.PuncturedLine
