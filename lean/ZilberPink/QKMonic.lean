import ZilberPink.QKDirection
import ZilberPink.QKRemainder
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# A monic coordinate for a nonzero polynomial

A linear change of variables keeps the total degree bounded.
Choosing its first column outside the top homogeneous zero locus
makes the leading coefficient in the first variable a unit.
-/

namespace ZilberPink.Separation.Nilpotence

noncomputable section

open MvPolynomial

variable {n : ℕ}

private def variableChange (x : Fin (n+1) → ℂ) (i : Fin (n+1)) : Poly (n+1) :=
  (if i = 0 then 0 else X i) + C (x i) * X 0

private lemma change_degree (x : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (variableChange x i).totalDegree ≤ 1 := by
  unfold variableChange
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · split <;> simp
  · exact (totalDegree_mul _ _).trans (by simp)

private def shear (x : Fin (n+1) → ℂ) : Poly (n+1) →ₐ[ℂ] Poly (n+1) :=
  aeval (variableChange x)

private lemma shear_comp (x y : Fin (n+1) → ℂ)
    (h : y 0 * x 0 = 1) (hh : ∀ i, i ≠ 0 → x i + y i * x 0 = 0) :
    (shear x).comp (shear y) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [shear, AlgHom.comp_apply, AlgHom.id_apply, aeval_X,
      variableChange, if_true, zero_add, map_mul, aeval_C, algebraMap_eq]
    rw [← mul_assoc, ← map_mul, h, map_one, one_mul]
  · simp only [shear, AlgHom.comp_apply, AlgHom.id_apply, aeval_X,
      variableChange, if_neg hi, if_true, zero_add, map_add, map_mul,
      aeval_C, algebraMap_eq]
    rw [add_assoc, ← mul_assoc, ← map_mul, ← add_mul, ← map_add, hh i hi]
    simp

private def changeEquiv (x : Fin (n+1) → ℂ) (hx : x 0 ≠ 0) :
    Poly (n+1) ≃ₐ[ℂ] Poly (n+1) := by
  let y := fun i => if i = 0 then (x 0)⁻¹ else -(x i * (x 0)⁻¹)
  refine AlgEquiv.ofAlgHom (shear x) (shear y) (shear_comp _ _ ?_ ?_)
    (shear_comp _ _ ?_ ?_)
  · simp [y, hx]
  · intro i hi
    simp [y, hi, hx]
  · simp [y, hx]
  · intro i hi
    simp [y, hi]

private lemma shear_along (x : Fin (n+1) → ℂ) (p : Poly (n+1)) :
    ((finSuccEquiv ℂ n) (shear x p)).map (eval 0) = along x p := by
  have hc (a : ℂ) : finSuccEquiv ℂ n (C a) = Polynomial.C (C a) :=
    (finSuccEquiv ℂ n).commutes a
  induction p using MvPolynomial.induction_on with
  | C a => simp [shear, along, hc, Polynomial.algebraMap_eq]
  | add p q ih iq => rw [map_add, map_add, Polynomial.map_add, ih, iq, map_add]
  | mul_X p i ih =>
    rw [map_mul, map_mul, Polynomial.map_mul, ih, map_mul]
    congr 1
    cases i using Fin.cases <;>
      simp [shear, variableChange, along, hc, finSuccEquiv_X_zero, finSuccEquiv_X_succ]

structure MonicCoordinate (δ : Poly (n+1)) where
  e : Poly (n+1) ≃+* Polynomial (Poly n)
  Q : Polynomial (Poly n)
  monic : Q.Monic
  degree : Q.natDegree = δ.totalDegree
  bounded_Q : Bounded Q Q.natDegree
  multiple : δ ∣ e.symm Q
  bounded : ∀ p, Bounded (e p) p.totalDegree

lemma exists_monicCoordinate {δ : Poly (n+1)} (hδ : δ ≠ 0) :
    Nonempty (MonicCoordinate δ) := by
  obtain ⟨x, hx, ht⟩ := exists_direction hδ
  let e := ((changeEquiv x hx).trans (finSuccEquiv ℂ n)).toRingEquiv
  have hb (p : Poly (n+1)) : Bounded (e p) p.totalDegree := by
    intro i hi
    exact (totalDegree_coeff_finSuccEquiv_add_le (shear x p) i hi).trans
      (degree_aeval_le (variableChange x) (change_degree x) p)
  have hc : (e δ).coeff δ.totalDegree ≠ 0 := by
    intro he
    apply ht
    rw [← shear_along, Polynomial.coeff_map]
    change eval 0 ((e δ).coeff δ.totalDegree) = 0
    rw [he, map_zero]
  have he : e δ ≠ 0 := by simpa using hδ
  have hu := hb δ (e δ).natDegree (Polynomial.leadingCoeff_ne_zero.mpr he)
  have hd : (e δ).natDegree = δ.totalDegree :=
    le_antisymm (le_trans (Nat.le_add_left _ _) hu) (Polynomial.le_natDegree_of_ne_zero hc)
  have hz : (e δ).leadingCoeff.totalDegree = 0 := by
    rw [Polynomial.coeff_natDegree, hd] at hu
    omega
  let c := (e δ).leadingCoeff.coeff 0
  have hl : (e δ).leadingCoeff = C c := totalDegree_eq_zero_iff_eq_C.mp hz
  have hne : c ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    exact (Polynomial.leadingCoeff_ne_zero.mpr he) hl
  let Q := Polynomial.C (C c⁻¹) * e δ
  have hm : Q.Monic := by
    unfold Q Polynomial.Monic
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hl,
      ← map_mul, inv_mul_cancel₀ hne, map_one]
  have hd' : Q.natDegree = δ.totalDegree := by
    unfold Q
    rw [Polynomial.natDegree_C_mul (by simp [hne]), hd]
  refine ⟨⟨e, Q, hm, hd', ?_, ?_, hb⟩⟩
  · rw [hd']
    simpa only [totalDegree_C, zero_add] using (hb δ).C_mul (C c⁻¹)
  · unfold Q
    rw [map_mul, RingEquiv.symm_apply_apply]
    exact dvd_mul_left _ _

end

end ZilberPink.Separation.Nilpotence
