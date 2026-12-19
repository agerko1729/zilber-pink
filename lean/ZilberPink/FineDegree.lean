import ZilberPink.FineSpecializationHeight
import ZilberPink.ParameterField

/-!
# Relative degree bounds for algebraic lifts

Adjoin one coordinate at a time. The cost is
multiplicative in the initial field degree, without
a bound on the degree of the projected point.
-/

namespace ZilberPink.Precision

open Separation MvPolynomial
noncomputable section

variable {n k b D : ℕ} {K L : CoeffField} [NumberField L]

private theorem field_of_specialization {p : JetRing (n+1)} (hp : p.totalDegree ≤ b)
    (hd : 0 < D) (hd' : D ≤ 2^b) (hc : ClearPoly K D b p) (hle : K ≤ L)
    {t : Fin n → L} {z : ℂ} (hn : specializeHead p (algebraMap L ℂ ∘ t) ≠ 0)
    (he : (specializeHead p (algebraMap L ℂ ∘ t)).eval z = 0) :
    ∃ (J : CoeffField) (_ : NumberField J), L ≤ J ∧ z ∈ J ∧ Module.finrank ℚ J ≤ Module.finrank ℚ L * b := by
  have hc' : ClearPoly L D b p := fun e => (hc e).of_le hle
  obtain ⟨q,hq,hdeg,_⟩ := hc'.exists_preimage hd hd'
  let f := finSuccEquiv L n q
  let s := f.map (eval t)
  have hf (i) : (finSuccEquiv ℂ n p).coeff i = (f.coeff i).map (algebraMap L ℂ) := by
    ext e
    simp only [hq,f,finSuccEquiv_coeff_coeff,coeff_map]
  have hs : specializeHead p (algebraMap L ℂ ∘ t) = s.map (algebraMap L ℂ) := by
    ext i
    simp only [specializeHead,s,Polynomial.coeff_map,hf]
    exact (MvPolynomial.map_eval _ _ _).symm
  rw [hs,Polynomial.eval_map] at he
  have hs' : s ≠ 0 := fun h => hn (by rw [hs,h,Polynomial.map_zero])
  have hsd : s.natDegree ≤ b := by
    apply Polynomial.natDegree_map_le.trans
    rw [show f = finSuccEquiv L n q from rfl,natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ _).trans (hdeg.le.trans hp)
  let v := Polynomial.C s.leadingCoeff⁻¹ * s
  have hv : v.Monic := by
    change (Polynomial.C s.leadingCoeff⁻¹ * s).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hs')]
  have hz : v.eval₂ (algebraMap L ℂ) z = 0 := by unfold v; rw [Polynomial.eval₂_mul,he,mul_zero]
  obtain ⟨J,hJ,hi,hz,hr⟩ := Energy.Characters.Equation.field_of_root hv hz
  exact ⟨J,hJ,hi,hz,hr.trans (Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le _ _).trans hsd))⟩

theorem field_of_specializations {p : Fin k → JetRing (n+1)}
    (hd : 0 < D) (hd' : D ≤ 2^b) (hp : ∀ i, (p i).totalDegree ≤ b ∧ ClearPoly K D b (p i)) (hle : K ≤ L)
    {t : Fin n → ℂ} (ht : ∀ i, t i ∈ L) {y : Fin k → ℂ}
    (hr : ∀ i, specializeHead (p i) t ≠ 0 ∧ (specializeHead (p i) t).eval (y i) = 0) :
    ∃ (J : CoeffField) (_ : NumberField J), L ≤ J ∧ (∀ i, y i ∈ J) ∧ Module.finrank ℚ J ≤ Module.finrank ℚ L * b^k := by
  have hh (S : Finset (Fin k)) :
      ∃ (J : CoeffField) (_ : NumberField J), L ≤ J ∧ (∀ i ∈ S, y i ∈ J) ∧
        Module.finrank ℚ J ≤ Module.finrank ℚ L * b^S.card := by
    induction S using Finset.induction_on with
    | empty => exact ⟨L,inferInstance,le_rfl,by simp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨J,fJ,hJ,hm,hb⟩ := ih
      letI := fJ
      let v : Fin n → J := fun j => ⟨t j,hJ (ht j)⟩
      obtain ⟨E,fE,hE,hy,he⟩ := field_of_specialization (t := v) (hp i).1 hd hd' (hp i).2 (hle.trans hJ) (hr i).1 (hr i).2
      refine ⟨E,fE,hJ.trans hE,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hy
        exact hE (hm j hj)
      rw [Finset.card_insert_of_notMem hi,pow_succ,← mul_assoc]
      exact he.trans (Nat.mul_le_mul_right _ hb)
  simpa only [Finset.mem_univ,true_implies,Finset.card_univ,Fintype.card_fin] using hh Finset.univ

end
end ZilberPink.Precision
