import ZilberPink.QKField
import ZilberPink.QKMinor
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# A bounded equation for the remaining torsion

An iterate of order equal to the free rank lands in the space of
relations over the fraction field. A single minor, of degree bounded
by that rank times the degree of the relations, clears denominators.
-/

namespace ZilberPink.Separation

noncomputable section

open MvPolynomial Nilpotence

variable {n k : ℕ} {ι : Type} [Fintype ι]

private lemma degree_minor {A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)}
    {D : ℕ} (h : ∀ i j, (A i j).totalDegree ≤ D) : A.det.totalDegree ≤ D*k := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have hh : (∏ i, A (σ i) i).totalDegree ≤ D*k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin k, D := Finset.sum_le_sum fun i _ => h _ _
      _ = _ := by simp [mul_comm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa [he] using hh
  · simpa [he, Units.smul_def, totalDegree_neg] using hh

theorem exists_torsion (D : ℕ) (G : Set (ι → MvPolynomial (Fin n) ℂ))
    (hG : ∀ x ∈ G, ∀ i, (x i).totalDegree ≤ D)
    (T : Module.End (MvPolynomial (Fin n) ℂ) (ι → MvPolynomial (Fin n) ℂ))
    (hs : ∀ x ∈ Submodule.span (MvPolynomial (Fin n) ℂ) G,
      T x ∈ Submodule.span (MvPolynomial (Fin n) ℂ) G)
    (hn : ∃ N : ℕ, ∀ x, (T^N) x ∈ Submodule.span (MvPolynomial (Fin n) ℂ) G) :
    ∃ δ : MvPolynomial (Fin n) ℂ, δ ≠ 0 ∧ δ.totalDegree ≤ D * Fintype.card ι ∧
      ∀ x, δ • (T ^ Fintype.card ι) x ∈ Submodule.span (MvPolynomial (Fin n) ℂ) G := by
  let R := MvPolynomial (Fin n) ℂ
  let f := algebraMap R (FractionRing R)
  obtain ⟨k, hk, A, t, hA, hd, he⟩ := exists_basis_minor f G
  refine ⟨(A.submatrix t id).det, hd, ?_, ?_⟩
  · exact (degree_minor (A := A.submatrix t id) fun i j => hG _ (hA j) (t i)).trans
      (Nat.mul_le_mul_left D hk)
  obtain ⟨N, hN⟩ := hn
  have hu : A.mulVecLin.range ≤ Submodule.span R G := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.span_mono (Set.range_subset_iff.mpr hA)
  intro x
  apply hu
  apply clear_minor f (IsFractionRing.injective R (FractionRing R)) A t
  rw [he]
  exact power_fieldSpan f G T hs (hN x)

end

end ZilberPink.Separation
