import ZilberPink.InfinitesimalFramed

/-!
# Coordinates for all numerator matrices of a fixed splitting profile
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PlaneFlag
variable {P : Finset ℂ} {d : Fin r → ℤ} {N M Q R : PolMat r} {t : ℂ}

abbrev Columns (d : Fin r → ℤ) (m : ℤ) := Σ i j : Fin r, Fin ((m+d i-d j+1).toNat)

def coefficients (d : Fin r → ℤ) (m : ℤ) (Q : PolMat r) (c : Columns d m) :=
  (Q c.1 c.2.1).coeff c.2.2.val

def assemble (d : Fin r → ℤ) (m : ℤ) : (Columns d m → ℂ) →ₗ[ℂ] PolMat r where
  toFun u i j := ∑ k : Fin ((m+d i-d j+1).toNat), Polynomial.monomial k.val (u ⟨i,j,k⟩)
  map_add' u v := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c u := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,Polynomial.smul_monomial]

variable {m : ℤ} (u : Columns d m → ℂ)

theorem assemble_entry (i j : Fin r) :
    assemble d m u i j = ∑ k : Fin ((m+d i-d j+1).toNat), Polynomial.monomial k.val (u ⟨i,j,k⟩) := rfl

theorem coefficients_assemble : coefficients d m (assemble d m u) = u := by
  funext ⟨i,j,k⟩
  rw [coefficients,assemble_entry,Polynomial.finsetSum_coeff,Finset.sum_eq_single k]
  · exact Polynomial.coeff_monomial_same ..
  · exact fun l _ hl => Polynomial.coeff_monomial_of_ne _ (Fin.val_injective.ne hl.symm)
  simp

theorem profile_assemble : Profile d m (assemble d m u) := by
  intro i j hn
  by_contra! hh
  have hv := Polynomial.leadingCoeff_ne_zero.mpr hn
  let s := (assemble d m u i j).natDegree
  change (assemble d m u i j).coeff s ≠ 0 at hv
  apply hv
  rw [assemble_entry,Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ => ?_
  apply Polynomial.coeff_monomial_of_ne
  have := k.isLt
  unfold s
  omega

theorem Profile.assemble_coefficients (h : Profile d m Q) : assemble d m (coefficients d m Q) = Q := by
  ext i j k
  by_cases hk : k < (m+d i-d j+1).toNat
  · exact congrFun (coefficients_assemble (coefficients d m Q)) ⟨i,j,⟨k,hk⟩⟩
  have hz (R : PolMat r) (hR : Profile d m R) : (R i j).coeff k = 0 := by
    by_cases he : R i j = 0
    · rw [he,Polynomial.coeff_zero]
    have := hR i j he
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact (hz _ (profile_assemble _)).trans (hz Q h).symm

theorem Profile.bound {b : ℕ} (h : Profile d m Q) (hb : ∀ i j, m+d i-d j ≤ (b:ℤ)) : DegreeLE Q b := by
  intro i j
  by_cases he : Q i j = 0
  · simp [he]
  exact_mod_cast (h i j he).trans (hb i j)

end Infinitesimal
end
end ZilberPink.Fuchsian
