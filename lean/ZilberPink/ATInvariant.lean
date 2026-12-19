import ZilberPink.ATFrame
import ZilberPink.ATFrameLattice
import ZilberPink.APPadic

/-!
# Continuity and invariant lattices for the matrix action
-/

namespace ZilberPink.Arithmetic.MovingData

open Set Coordinates

variable {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal]
    {r t : ℕ} {E : IntegralEmbedding (r * r) t} {I : Type*}

theorem continuous_action {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] {σ : N →* Square K r}
    (D : MovingData σ E) (hc : Continuous σ) (x : Fin t → K) :
    Continuous (fun g => D.action g x) :=
  D.frame.continuous_extension (hc.subtype_mk _) ((E.asVector K).continuous_of_finiteDimensional.comp
    continuous_subtype_val) x

theorem integer_lattice {σ : N →* Square ℚ r} (D : MovingData σ E)
    (R : I → Square ℤ r) (hu : range σ ⊆ range fun j => (R j).map (Int.castRingHom ℚ)) :
    ∃ M : Submodule ℤ (Fin t → ℚ), M.FG ∧ Submodule.span ℚ (M : Set (Fin t → ℚ)) = ⊤ ∧
      ∀ g x, x ∈ M → D.action g x ∈ M := by
  obtain ⟨B, hB, hb⟩ := exists_integer_lattice_bound σ R hu
  exact D.frame.invariant_lattice ℤ B hB hb

theorem padic_lattice {p : ℕ} [Fact p.Prime] {σ : N →* Square ℚ_[p] r} (D : MovingData σ E)
    (R : I → Square ℤ r) (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom ℚ_[p]))) :
    ∃ M : Submodule ℤ_[p] (Fin t → ℚ_[p]), M.FG ∧ Submodule.span ℚ_[p] (M : Set (Fin t → ℚ_[p])) = ⊤ ∧
      ∀ g x, x ∈ M → D.action g x ∈ M := by
  obtain ⟨B, hB, hb⟩ := exists_padic_lattice_bound σ R hu
  exact D.frame.invariant_lattice ℤ_[p] B hB hb

end ZilberPink.Arithmetic.MovingData
