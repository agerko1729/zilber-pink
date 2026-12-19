import ZilberPink.QKDirection
import ZilberPink.PrimeChartLocus

/-!
# A monic coordinate for the complement of a hypersurface

The change of coordinates is a plane shear in the
chosen direction and is a homeomorphism over the complex numbers.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates Separation.Nilpotence MvPolynomial

noncomputable section

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

private def tiltVar (v : Vec (n+1)) (i : Fin (n+1)) : Poly (n+1) :=
  (if i = 0 then 0 else X i) + C (v i) * X 0

private theorem degree_tiltVar (v : Vec (n+1)) (i : Fin (n+1)) : (tiltVar v i).totalDegree ≤ 1 := by
  unfold tiltVar
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · split <;> simp
  · exact (totalDegree_mul _ _).trans (by simp)

def tilt (v : Vec (n+1)) (hv : v 0 ≠ 0) : Vec (n+1) ≃ₜ Vec (n+1) where
  toFun x i := (if i = 0 then 0 else x i) + v i * x 0
  invFun x i := if i = 0 then x 0 / v 0 else x i - v i * (x 0 / v 0)
  left_inv x := by ext i; by_cases h : i = 0 <;> simp [h,hv]
  right_inv x := by ext i; by_cases h : i = 0 <;> simp [h]; field_simp
  continuous_toFun := continuous_pi fun i => by by_cases h : i = 0 <;> simp only [h,ite_true,ite_false] <;> fun_prop
  continuous_invFun := continuous_pi fun i => by by_cases h : i = 0 <;> simp only [h,ite_true,ite_false] <;> fun_prop

private theorem eval_tilt (v : Vec (n+1)) (hv : v 0 ≠ 0) (p : Poly (n+1)) (x : Vec (n+1)) :
    eval x (aeval (tiltVar v) p) = eval (tilt v hv x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,aeval_X,eval_X]
    by_cases h : i = 0 <;> simp [tiltVar,tilt,h]

private theorem eval_line (v : Vec (n+1)) (p : Poly (n+1)) :
    ((finSuccEquiv ℂ n) (aeval (tiltVar v) p)).map (eval 0) = along v p := by
  have hc (a : ℂ) : finSuccEquiv ℂ n (C a) = Polynomial.C (C a) := (finSuccEquiv ℂ n).commutes a
  induction p using MvPolynomial.induction_on with
  | C a => simp [along,hc,Polynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,Polynomial.map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,Polynomial.map_mul,hp,map_mul]
    congr 1
    cases i using Fin.cases <;> simp [tiltVar,along,hc,finSuccEquiv_X_zero,finSuccEquiv_X_succ]

theorem monic_tilt_of (p : Poly (n+1)) (v : Vec (n+1)) (hv : v 0 ≠ 0)
    (hn : (along v p).coeff p.totalDegree ≠ 0) :
    ∃ f : Polynomial (Poly n), f.Monic ∧
      ∀ y, eval (tilt v hv y) p ≠ 0 ↔ f.eval₂ (eval (Fin.tail y)) (y 0) ≠ 0 := by
  let g := (finSuccEquiv ℂ n) (aeval (tiltVar v) p)
  have h : g.coeff p.totalDegree ≠ 0 := by
    intro he
    apply hn
    rw [← eval_line,Polynomial.coeff_map]
    change eval 0 (g.coeff p.totalDegree) = 0
    rw [he,map_zero]
  have hg : g ≠ 0 := fun he => h (by rw [he,Polynomial.coeff_zero])
  have hb := (totalDegree_coeff_finSuccEquiv_add_le (aeval (tiltVar v) p) g.natDegree
    (Polynomial.leadingCoeff_ne_zero.mpr hg)).trans (degree_aeval_le _ (degree_tiltVar v) p)
  change g.leadingCoeff.totalDegree + g.natDegree ≤ p.totalDegree at hb
  have hd := Polynomial.le_natDegree_of_ne_zero h
  have hz : g.leadingCoeff.totalDegree = 0 := by omega
  let c := g.leadingCoeff.coeff 0
  have hl : g.leadingCoeff = C c := totalDegree_eq_zero_iff_eq_C.mp hz
  have hc : c ≠ 0 := by
    intro he
    rw [he,map_zero] at hl
    exact Polynomial.leadingCoeff_ne_zero.mpr hg hl
  let f := Polynomial.C (C c⁻¹) * g
  refine ⟨f,?_,fun y => ?_⟩
  · unfold f Polynomial.Monic
    rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,hl,← map_mul,inv_mul_cancel₀ hc,map_one]
  · rw [← eval_tilt]
    have he : g.eval₂ (eval (Fin.tail y)) (y 0) = eval y (aeval (tiltVar v) p) := by
      rw [← PrimeChart.eval_cons,Fin.cons_self_tail]
      exact congrArg (eval y) ((finSuccEquiv ℂ n).symm_apply_apply _)
    simp [f,he,hc]

theorem monic_tilt {p : Poly (n+1)} (hp : p ≠ 0) :
    ∃ (v : Vec (n+1)) (hv : v 0 ≠ 0) (f : Polynomial (Poly n)), f.Monic ∧
      ∀ y, eval (tilt v hv y) p ≠ 0 ↔ f.eval₂ (eval (Fin.tail y)) (y 0) ≠ 0 := by
  obtain ⟨v,hv,hn⟩ := exists_direction hp
  exact ⟨v,hv,monic_tilt_of p v hv hn⟩

theorem monic_coordinates {p : Poly (n+1)} (hp : p ≠ 0) :
    ∃ (e : Vec (n+1) ≃ₜ Vec (n+1)) (f : Polynomial (Poly n)), f.Monic ∧
      ∀ y, eval (e y) p ≠ 0 ↔ f.eval₂ (eval (Fin.tail y)) (y 0) ≠ 0 := by
  obtain ⟨v,hv,f,hm,he⟩ := monic_tilt hp
  exact ⟨tilt v hv,f,hm,he⟩

end
end ZilberPink.PathCover.PolynomialOpen
