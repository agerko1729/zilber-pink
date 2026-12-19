import ZilberPink.ZKEigen
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Kronecker's theorem for eigenvalues of an integral matrix

The reduction to an adjoined number field follows Mathlib's
proof of the root of unity criterion for Mahler measure one.
-/

namespace ZilberPink.Energy.Hermitian

open Polynomial IntermediateField Matrix

theorem integer_root_power (p : Polynomial ℤ) (hm : p.Monic)
    (h : ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≤ 1) {x : ℂ} (hx : aeval x p = 0) (hn : x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ x ^ m = 1 := by
  have hi : IsIntegral ℤ x := ⟨p, hm, hx⟩
  let K := ℚ⟮x⟯
  letI : NumberField K := { to_charZero := ℚ⟮x⟯.charZero, to_finiteDimensional := adjoin.finiteDimensional hi.tower_top }
  let y : K := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have hy : IsIntegral ℤ y := coe_isIntegral_iff.mp hi
  have he : y ≠ 0 := fun hh => hn (congrArg Subtype.val hh)
  have hm' (φ : K →+* ℂ) : φ (aeval y p) = aeval (φ y) p := by
    conv_rhs => rw [← Polynomial.map_id (p := p)]
    exact p.map_aeval_eq_aeval_map (by ext; simp) y
  have hz : aeval y p = 0 := by
    apply (algebraMap K ℂ).injective
    rw [hm', map_zero]
    exact hx
  obtain ⟨m, hp, hh⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ he hy
    (fun φ => h _ (by rw [← hm', hz, map_zero]))
  exact ⟨m, hp, congrArg (algebraMap K ℂ) hh⟩

variable {r : ℕ} {A : Mat r}

theorem PolynomialGrowth.root_power (h : PolynomialGrowth A) (ha : IsUnit A)
    (J : Matrix (Fin r) (Fin r) ℤ) (hj : J.map (algebraMap ℤ ℂ) = A)
    {x : ℂ} (hx : A.charpoly.IsRoot x) : ∃ m : ℕ, 0 < m ∧ x ^ m = 1 := by
  have he (y : ℂ) : A.charpoly.IsRoot y ↔ aeval y J.charpoly = 0 := by
    rw [← hj, Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def]
  have hn : x ≠ 0 := by
    rintro rfl
    have ht : Module.End.HasEigenvalue A.mulVecLin 0 := by
      rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
    have hz : A.mulVec v = 0 := hv.apply_eq_smul.trans (zero_smul ..)
    exact hv.2 ((Matrix.mulVec_injective_iff_isUnit.mpr ha) (hz.trans (mulVec_zero _).symm))
  exact integer_root_power _ J.charpoly_monic (fun z hz => h.root_le_one ((he z).mpr hz)) ((he x).mp hx) hn

end ZilberPink.Energy.Hermitian
