import ZilberPink.RelativePuncturesRegion
import ZilberPink.AALDirection

/-!
# A direction of maximal degree in the fiber variables

Specialize only the parameter variables. Choose a direction
over the algebraic numbers for a specialization of maximal
degree, so the leading term is independent of translations
in the remaining fiber directions.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates MvPolynomial Separation.Nilpotence Set

noncomputable section

variable {d k : ℕ}

theorem subst_eval {ι κ : Type*} (t : ι → MvPolynomial κ ℂ) (v : κ → ℂ)
    (p : MvPolynomial ι ℂ) : eval v (aeval t p) = eval (fun i => eval v (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,aeval_X,eval_X]

def fiberPoly (p : Poly (d+k)) (x : Vec d) : Poly k := aeval (Fin.append (C ∘ x) X) p

theorem eval_fiberPoly (p : Poly (d+k)) (x : Vec d) (y : Vec k) :
    eval y (fiberPoly p x) = eval (Fin.append x y) p := by
  rw [fiberPoly,subst_eval]
  have he : (fun i => eval y (Fin.append (C ∘ x) X i)) = Fin.append x y := by
    ext i
    induction i using Fin.addCases <;> simp
  rw [he]

private theorem bounded_degree (p : Poly (d+k)) : ∃ N : ℕ, ∀ x : Vec d, (fiberPoly p x).totalDegree ≤ N := by
  unfold fiberPoly
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨max m n,fun x => ?_⟩
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le_max (hm x) (hn x))
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    refine ⟨m+1,fun x => ?_⟩
    rw [map_mul,aeval_X]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add (hm x) ?_)
    induction i using Fin.addCases <;> simp

theorem exists_max_fiber {p : Poly (d+k)} (hp : p ≠ 0) :
    ∃ x : Vec d, fiberPoly p x ≠ 0 ∧ ∀ y, (fiberPoly p y).totalDegree ≤ (fiberPoly p x).totalDegree := by
  let S : Set ℕ := {a | ∃ x : Vec d, fiberPoly p x ≠ 0 ∧ (fiberPoly p x).totalDegree = a}
  have hn : S.Nonempty := by
    by_contra h
    apply hp
    apply MvPolynomial.funext
    intro y
    have he : fiberPoly p (HodgeSum.left y) = 0 := by
      by_contra he
      exact h ⟨_,_,he,rfl⟩
    rw [← append_left_right y,← eval_fiberPoly,he,map_zero,map_zero]
  have hb : BddAbove S := by
    obtain ⟨N,hN⟩ := bounded_degree p
    exact ⟨N,by rintro _ ⟨x,_,rfl⟩; exact hN x⟩
  obtain ⟨x,hx,he⟩ := Nat.sSup_mem hn hb
  refine ⟨x,hx,fun y => ?_⟩
  by_cases hy : fiberPoly p y = 0
  · simp [hy]
  rw [he]
  exact le_csSup hb ⟨y,hy,rfl⟩

private def axis (v : Vec (k+1)) (i : Fin (k+1)) : Poly (k+1) :=
  (if i = 0 then 0 else X i) + C (v i) * X 0

def tilted (v : Vec (k+1)) (p : Poly (k+1)) : Polynomial (Poly k) :=
  finSuccEquiv ℂ k (aeval (axis v) p)

theorem eval_tilted (v : Vec (k+1)) (hv : v 0 ≠ 0) (p : Poly (k+1)) (y : Vec k) (z : ℂ) :
    (tilted v p).eval₂ (eval y) z = eval (tilt v hv (Fin.cons z y)) p := by
  rw [← PrimeChart.eval_cons,tilted,AlgEquiv.symm_apply_apply,subst_eval]
  have he : (fun i => eval (Fin.cons z y) (axis v i)) = tilt v hv (Fin.cons z y) := by
    ext i
    by_cases h : i = 0 <;> simp [h,axis,tilt]
  rw [he]

private theorem tilted_zero (v : Vec (k+1)) (p : Poly (k+1)) :
    (tilted v p).map (eval 0) = Separation.Nilpotence.along v p := by
  unfold tilted
  have hc (a : ℂ) : finSuccEquiv ℂ k (C a) = Polynomial.C (C a) := (finSuccEquiv ℂ k).commutes a
  induction p using MvPolynomial.induction_on with
  | C a => simp [Separation.Nilpotence.along,hc,Polynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,Polynomial.map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,Polynomial.map_mul,hp,map_mul]
    congr 1
    cases i using Fin.cases <;> simp [axis,Separation.Nilpotence.along,hc,finSuccEquiv_X_zero,finSuccEquiv_X_succ]

theorem tilted_top (v : Vec (k+1)) (p : Poly (k+1)) (i : ℕ) (hi : p.totalDegree ≤ i) (w : Vec k) :
    eval w ((tilted v p).coeff i) = (Separation.Nilpotence.along v p).coeff i ∧
      (p.totalDegree < i → eval w ((tilted v p).coeff i) = 0) := by
  rw [← tilted_zero,Polynomial.coeff_map]
  by_cases he : (tilted v p).coeff i = 0
  · simp [he]
  have ha (j) : (axis v j).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans (by simp)))
    split <;> simp
  have hb := (totalDegree_coeff_finSuccEquiv_add_le (aeval (axis v) p) i he).trans (degree_aeval_le _ ha p)
  change ((tilted v p).coeff i).totalDegree + i ≤ p.totalDegree at hb
  have hz : ((tilted v p).coeff i).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp hz,eval_C,eval_C]
  exact ⟨rfl,by omega⟩

end
end ZilberPink.PathCover.PolynomialOpen
