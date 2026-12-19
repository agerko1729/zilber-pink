import ZilberPink.ComponentAction

/-!
# Passing a property of optima through a closed decomposition
-/

namespace ZilberPink

open Set TopologicalSpace

variable {X : Type} [TopologicalSpace X]

def FiniteWith (d : Subvariety X → ℤ) (P : Subvariety X → Prop) (A : Set X) : Prop :=
  (optima d (inside A)).Finite ∧ ∀ Z ∈ optima d (inside A), P Z

variable {d : Subvariety X → ℤ} {P : Subvariety X → Prop} {A B : Set X}

theorem optimal_restrict {Z : Subvariety X} (h : Z ∈ optima d (inside A)) (hZ : (Z : Set X) ⊆ B)
    (hle : B ⊆ A) : Z ∈ optima d (inside B) :=
  ⟨hZ,fun W hw => h.2 W (fun _ hx => hle (hw hx))⟩

theorem FiniteWith.of_components [NoetherianSpace X] (ha : IsClosed A)
    (h : ∀ Y ∈ maximalMembers (inside A), FiniteWith d P (Y : Set X)) : FiniteWith d P A := by
  have he (Z) (hz : Z ∈ optima d (inside A)) :
      ∃ Y ∈ maximalMembers (inside A), Z ∈ optima d (inside (Y : Set X)) := by
    obtain ⟨Y,hy,hZY⟩ := exists_maximal_inside ha hz.1
    exact ⟨Y,hy,optimal_restrict hz hZY hy.1⟩
  have hf := (finite_maximalMembers_inside ha).biUnion (fun Y hy => (h Y hy).1)
  refine ⟨hf.subset ?_,fun Z hz => ?_⟩
  · intro Z hz
    obtain ⟨Y,hy,h'⟩ := he Z hz
    exact mem_iUnion₂.mpr ⟨Y,hy,h'⟩
  obtain ⟨Y,hy,h'⟩ := he Z hz
  exact (h Y hy).2 Z h'

end ZilberPink
