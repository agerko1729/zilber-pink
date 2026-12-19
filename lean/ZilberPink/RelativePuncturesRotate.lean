import ZilberPink.RelativePuncturesDegree
import ZilberPink.RelativePuncturesResultant

/-!
# The relative shear and its polynomial
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates Coordinates.ProjectiveModel MvPolynomial Separation.Nilpotence

noncomputable section

variable {d k : ℕ} (v : Vec (k+1)) (hv : v 0 ≠ 0)

def rotate : Vec ((d+k)+1) ≃ₜ Vec (d+(k+1)) where
  toFun y := Fin.append (HodgeSum.left (Fin.tail y)) (tilt v hv (Fin.cons (y 0) (HodgeSum.right (Fin.tail y))))
  invFun y :=
    let w := (tilt v hv).symm (HodgeSum.right y)
    Fin.cons (w 0) (Fin.append (HodgeSum.left y) (Fin.tail w))
  left_inv y := by
    simp only [HodgeSum.left_append,HodgeSum.right_append,Homeomorph.symm_apply_apply,Fin.cons_zero,
      Fin.tail_cons,append_left_right,Fin.cons_self_tail]
  right_inv y := by
    simp only [Fin.cons_zero,Fin.tail_cons,HodgeSum.left_append,HodgeSum.right_append,Fin.cons_self_tail,
      Homeomorph.apply_symm_apply,append_left_right]
  continuous_toFun := by
    have ht : Continuous (Fin.tail : Vec ((d+k)+1) → Vec (d+k)) := continuous_pi fun i => continuous_apply i.succ
    have hr := continuous_right.comp ht
    apply (Fin.continuous_append d (k+1)).comp ((continuous_left.comp ht).prodMk ((tilt v hv).continuous.comp ?_))
    fun_prop
  continuous_invFun := by
    have hw : Continuous (fun y : Vec (d+(k+1)) => (tilt v hv).symm (HodgeSum.right y)) :=
      (tilt v hv).symm.continuous.comp continuous_right
    have ht : Continuous (Fin.tail : Vec (k+1) → Vec k) := continuous_pi fun i => continuous_apply i.succ
    have ha := (Fin.continuous_append d k).comp (continuous_left.prodMk (ht.comp hw))
    refine continuous_pi fun i => ?_
    cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact (continuous_apply 0).comp hw
    · exact (continuous_apply _).comp ha

theorem left_rotate (y : Vec ((d+k)+1)) :
    HodgeSum.left (rotate v hv y) = HodgeSum.left (Fin.tail y) := HodgeSum.left_append _ _

theorem rotate_cons (x : Vec d) (w : Vec k) (z : ℂ) :
    rotate v hv (Fin.cons z (Fin.append x w)) = Fin.append x (tilt v hv (Fin.cons z w)) := by
  change Fin.append (HodgeSum.left (Fin.append x w)) (tilt v hv (Fin.cons z (HodgeSum.right (Fin.append x w)))) = _
  rw [HodgeSum.left_append,HodgeSum.right_append]

private def rotatedVar : Fin (d+(k+1)) → Poly ((d+k)+1) :=
  Fin.append (fun i => X (Fin.castAdd k i).succ)
    (Fin.cons (C (v 0) * X 0) (fun i => X (Fin.natAdd d i).succ + C (v i.succ) * X 0))

def rotated (p : Poly (d+(k+1))) : Polynomial (Poly (d+k)) :=
  finSuccEquiv ℂ (d+k) (aeval (rotatedVar v) p)

theorem eval_rotated (p : Poly (d+(k+1))) (x : Vec (d+k)) (z : ℂ) :
    (rotated v p).eval₂ (eval x) z = eval (rotate v hv (Fin.cons z x)) p := by
  rw [← PrimeChart.eval_cons,rotated,AlgEquiv.symm_apply_apply,subst_eval]
  have he : (fun i => eval (Fin.cons z x) (rotatedVar v i)) = rotate v hv (Fin.cons z x) := by
    change _ = Fin.append (HodgeSum.left x) (tilt v hv (Fin.cons z (HodgeSum.right x)))
    ext i
    induction i using Fin.addCases with
    | left i => simp [rotatedVar,HodgeSum.left]
    | right i => cases i using Fin.cases <;> simp [rotatedVar,tilt,HodgeSum.right]
  rw [he]

include hv in
theorem rotated_coeff (p : Poly (d+(k+1))) (x : Vec d) (w : Vec k) (i : ℕ) :
    eval (Fin.append x w) ((rotated v p).coeff i) = eval w ((tilted v (fiberPoly p x)).coeff i) := by
  have he : (rotated v p).map (eval (Fin.append x w)) = (tilted v (fiberPoly p x)).map (eval w) := by
    apply Polynomial.funext
    intro z
    rw [← Polynomial.eval₂_eq_eval_map,← Polynomial.eval₂_eq_eval_map,eval_rotated v hv,rotate_cons,
      eval_tilted v hv,eval_fiberPoly]
  simpa only [Polynomial.coeff_map] using congrArg (fun p : Polynomial ℂ => p.coeff i) he

theorem exists_rotate {p : Poly (d+(k+1))} (hp : p ≠ 0) :
    ∃ v : Vec (k+1), (∀ i, IsAlgebraic ℚ (v i)) ∧ v 0 ≠ 0 ∧ rotated v p ≠ 0 ∧
      ∀ (x : Vec d) (w : Vec k),
        eval (Fin.append x w) (rotated v p).leadingCoeff = eval (Fin.append x 0) (rotated v p).leadingCoeff := by
  obtain ⟨a,ha,hmax⟩ := exists_max_fiber hp
  obtain ⟨v,hva,hv,hn⟩ := algebraic_direction ha
  let D := (fiberPoly p a).totalDegree
  let g := rotated v p
  have he (x : Vec d) (w : Vec k) : eval (Fin.append x w) (g.coeff D) = (Separation.Nilpotence.along v (fiberPoly p x)).coeff D :=
    (rotated_coeff v hv p x w D).trans (tilted_top v _ D (hmax x) w).1
  have hD : g.coeff D ≠ 0 := fun h => hn (by rw [← he a 0,h,map_zero])
  have hg : g ≠ 0 := fun h => hD (by rw [h,Polynomial.coeff_zero])
  have hdeg : g.natDegree = D := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hD)
    by_contra! hh
    apply Polynomial.leadingCoeff_ne_zero.mpr hg
    apply MvPolynomial.funext
    intro y
    have ht := (hmax (HodgeSum.left y)).trans_lt hh
    rw [← append_left_right y,map_zero]
    exact (rotated_coeff v hv p _ _ _).trans ((tilted_top v _ _ ht.le _).2 ht)
  refine ⟨v,hva,hv,hg,fun x w => ?_⟩
  change eval _ (g.coeff g.natDegree) = eval _ (g.coeff g.natDegree)
  rw [hdeg,he,he]

end
end ZilberPink.PathCover.PolynomialOpen
