import ZilberPink.ATMatrixSpan

/-!
# A finitely generated module containing the geometric matrices

Project the standard matrix units onto the span algebra with
a linear retraction. Their span over the coefficient ring
contains every matrix of the algebra with entries in that ring.
-/

namespace ZilberPink.Arithmetic

open Set

variable {K Γ : Type*} [Field K] [Group Γ] {r : ℕ} {N : Subgroup Γ} (σ : N →* Square K r)

theorem exists_lattice_bound (R : Type*) [CommRing R] [Algebra R K]
    (hσ : ∀ n i j, σ n i j ∈ range (algebraMap R K)) :
    ∃ B : Submodule R (matrixSpan σ), B.FG ∧ ∀ n, matrixSpanRep σ n ∈ B := by
  let j := (matrixSpan σ).val.toLinearMap
  obtain ⟨f, hf⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let g := fun ij : Fin r × Fin r => f (Matrix.single ij.1 ij.2 1)
  let B := Submodule.span R (range g)
  refine ⟨B, Submodule.fg_span (finite_range g), fun n => ?_⟩
  have he : f (σ n) = matrixSpanRep σ n := LinearMap.congr_fun hf (matrixSpanRep σ n)
  rw [← he, Matrix.matrix_eq_sum_single (σ n), map_sum]
  refine B.sum_mem fun i _ => ?_
  rw [map_sum]
  refine B.sum_mem fun k _ => ?_
  obtain ⟨c, hc⟩ := hσ n i k
  rw [show Matrix.single i k (σ n i k) = algebraMap R K c • Matrix.single i k (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one, hc], map_smul, IsScalarTower.algebraMap_smul]
  exact B.smul_mem c (Submodule.subset_span ⟨(i, k), rfl⟩)

theorem exists_integer_lattice_bound (σ : N →* Square ℚ r) {I : Type*} (R : I → Square ℤ r)
    (hu : range σ ⊆ range fun j => (R j).map (Int.castRingHom ℚ)) :
    ∃ B : Submodule ℤ (matrixSpan σ), B.FG ∧ ∀ n, matrixSpanRep σ n ∈ B := by
  refine exists_lattice_bound σ ℤ fun n i j => ?_
  obtain ⟨k, hk⟩ := hu (mem_range_self n)
  exact ⟨R k i j, congrFun (congrFun hk i) j⟩

end ZilberPink.Arithmetic
