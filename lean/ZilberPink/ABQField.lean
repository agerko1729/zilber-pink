import ZilberPink.ABQExtension
import ZilberPink.ABQMonodromy

/-!
# Dyadic enlargement under a finite field extension

The source group and both representations are inputs.
The fixed geometric image must occur in the supplied
matrix image. Containment in the generic group is only
needed after restriction to the specified field.
-/

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

open Module RationalLocus DyadicOrbit DyadicOrbit.MatrixRows

variable {V hs z}

theorem FullMonodromyLie.index_of_extension (h : V.FullMonodromyLie hs z) (x : X) (d : ℕ) :
    let q := finrank ℂ (Jets.groupPolynomials (V.genericGroup x) d)
    ∃ C : ℕ, 0 < C ∧ ∀ {Γ K F : Type} [Group Γ] [Field K] [Field F] [Algebra K F] [IsGalois K F]
      (τ : Γ →* Square ℤ_[2] r) (ρ : Γ →* (F ≃ₐ[K] F)) (L : IntermediateField K F) [FiniteDimensional K L],
      (V.dyadicLoops hs x).toHomUnits.range ≤ τ.toHomUnits.range →
      (∀ g, (overField τ ρ L g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] (V.genericGroup x)) →
      (action (overField τ ρ L) d).embedding.range.toAddSubgroup.index ≤ C*(finrank K L)^(q^2) := by
  obtain ⟨C,hC,hh⟩ := h.polynomial_dyadic_index x d
  refine ⟨C,hC,?_⟩
  intro Γ K F _ _ _ _ _ τ ρ L _ hG hτ
  obtain ⟨hne,hle⟩ := overField_index τ ρ L hG
  exact (hh (overField τ ρ L) hτ hne).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle _))

theorem FullMonodromyLie.index_of_kernel (h : V.FullMonodromyLie hs z) (x : X) (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {Γ K F : Type} [Group Γ] [Field K] [Field F] [Algebra K F]
      (τ : Γ →* Square ℤ_[2] r) (ρ : Γ →* (F ≃ₐ[K] F)) (L : IntermediateField K F),
      (V.dyadicLoops hs x).toHomUnits.range ≤ ρ.ker.map τ.toHomUnits →
      (∀ g, (overField τ ρ L g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] (V.genericGroup x)) →
      (action (overField τ ρ L) d).embedding.range.toAddSubgroup.index ≤ C := by
  obtain ⟨C,hC,hh⟩ := h.polynomial_dyadic_index x d
  refine ⟨C,hC,?_⟩
  intro Γ K F _ _ _ _ τ ρ L hG hτ
  have he := Subgroup.relIndex_eq_one.mpr (overField_contains_kernel τ ρ L hG)
  have hle := hh (overField τ ρ L) hτ (he.symm ▸ one_ne_zero)
  simpa only [he,one_pow,mul_one] using hle

end
end ZilberPink.Coordinates.Variation
