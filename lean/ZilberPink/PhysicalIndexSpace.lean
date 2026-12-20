import ZilberPink.InfinitesimalDegrees

/-!
# Dimensions of the two spaces in the residue index calculation
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal Module
noncomputable section

variable {r : ℕ} {d : Fin r → ℤ} {m : ℤ} {Q : PolMat r}

def space (d : Fin r → ℤ) (m : ℤ) := (assemble d m).range

theorem mem_space : Q ∈ space d m ↔ Profile d m Q := by
  constructor
  · rintro ⟨u,rfl⟩
    exact profile_assemble _
  exact fun h => ⟨_,h.assemble_coefficients⟩

instance (d : Fin r → ℤ) (m : ℤ) : FiniteDimensional ℂ (space d m) :=
  inferInstanceAs (FiniteDimensional ℂ (assemble d m).range)

theorem dimension (d : Fin r → ℤ) (m : ℤ) :
    finrank ℂ (space d m) = ∑ i, ∑ j, (m+d i-d j+1).toNat := by
  have h : Function.Injective (assemble d m) :=
    Function.LeftInverse.injective (g := coefficients d m) coefficients_assemble
  have he := (LinearEquiv.ofInjective _ h).finrank_eq
  change finrank ℂ (Columns d m → ℂ) = finrank ℂ (space d m) at he
  rw [← he,finrank_pi,Fintype.card_sigma]
  simp [Fintype.card_sigma]

theorem section_dimension (d : Fin r → ℤ) :
    finrank ℂ (space d 0) = finrank ℂ (space d (-2)) + r*r := by
  rw [dimension,dimension]
  have h (i j : Fin r) :
      (0+d i-d j+1).toNat + (0+d j-d i+1).toNat =
        ((-2+d i-d j+1).toNat + (-2+d j-d i+1).toNat) + 2 := by omega
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => h i j
  have ht (n : ℤ) : (∑ i, ∑ j, (n+d j-d i+1).toNat) = ∑ i, ∑ j, (n+d i-d j+1).toNat :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,ht 0,ht (-2)] at he
  rw [← mul_assoc] at he
  omega

end
end ZilberPink.Fuchsian.Physical
