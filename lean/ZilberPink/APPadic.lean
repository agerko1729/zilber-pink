import ZilberPink.APLattice
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Instances.Matrix

/-!
# Integral bounds for dense p-adic representations

The p-adic unit ball is closed, so a matrix in the
closure of integral matrices has p-adic integral entries.
-/

namespace ZilberPink.Arithmetic

open Set

variable {p r : ℕ} [Fact p.Prime] {I : Type*}

theorem padic_entry_of_mem_closure (R : I → Square ℤ r) {A : Square ℚ_[p] r}
    (h : A ∈ closure (range fun j => (R j).map (Int.castRingHom ℚ_[p]))) (i j : Fin r) :
    A i j ∈ range (algebraMap ℤ_[p] ℚ_[p]) := by
  have hc : IsClosed {T : Square ℚ_[p] r | ‖T i j‖ ≤ 1} :=
    isClosed_le ((continuous_apply j).comp (continuous_apply i)).norm continuous_const
  have hs : (range fun k => (R k).map (Int.castRingHom ℚ_[p])) ⊆ {T | ‖T i j‖ ≤ 1} := by
    rintro _ ⟨k, rfl⟩
    exact Padic.norm_int_le_one _
  exact ⟨⟨A i j, closure_minimal hs hc h⟩, rfl⟩

theorem exists_padic_lattice_bound {Γ : Type*} [Group Γ] {N : Subgroup Γ}
    (σ : N →* Square ℚ_[p] r) (R : I → Square ℤ r)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom ℚ_[p]))) :
    ∃ B : Submodule ℤ_[p] (matrixSpan σ), B.FG ∧ ∀ n, matrixSpanRep σ n ∈ B :=
  exists_lattice_bound σ ℤ_[p] fun n => padic_entry_of_mem_closure R (hu (mem_range_self n))

end ZilberPink.Arithmetic
