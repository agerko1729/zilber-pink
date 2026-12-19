import ZilberPink.RelativePuncturesParameters

/-!
# Pulling equations back along a relative shear

The cover of the parameter complement can be refined by
one principal open in the original ambient affine space.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Set Coordinates Coordinates.ProjectiveModel MvPolynomial PrimeChart.ArithmeticProjection

noncomputable section

variable {n d k : ℕ}

theorem algebraic_of_covariance (p : Poly n) (h : ∀ (σ : ArithmeticAut) v, eval (σ ∘ v) p = σ (eval v p)) :
    Algebraic p := by
  intro i
  apply algebraic_of_finite_orbit
  apply (finite_singleton (p.coeff i)).subset
  rintro _ ⟨σ,rfl⟩
  have he : MvPolynomial.map σ.toRingHom p = p := by
    apply MvPolynomial.funext
    intro v
    have hv : σ ∘ (σ.symm ∘ v) = v := funext fun j => σ.apply_symm_apply _
    rw [← hv,h]
    exact (MvPolynomial.map_eval σ.toRingHom _ p).symm
  have hi := congrArg (coeff i) he
  rw [coeff_map] at hi
  exact hi

theorem exists_arithmetic_good_equation {g : Polynomial (Poly n)} (hg : g ≠ 0) (ha : Covariant g) :
    ∃ p : Poly n, p ≠ 0 ∧ Algebraic p ∧
      ∀ x, eval x p ≠ 0 → eval x g.leadingCoeff ≠ 0 ∧ x ∈ good g.integralNormalization := by
  obtain ⟨f,hf,he,hh⟩ := exists_good_equation _ (Polynomial.monic_integralNormalization hg) (Covariant.normalized (d := n) (k := 0) ha)
  refine ⟨f * g.leadingCoeff,mul_ne_zero hf (Polynomial.leadingCoeff_ne_zero.mpr hg),?_,?_⟩
  · apply algebraic_of_covariance
    intro σ x
    rw [map_mul,map_mul,map_mul,he]
    exact congrArg _ (Covariant.coefficient (d := n) (k := 0) ha σ x g.natDegree)
  intro x hx
  rw [map_mul,mul_ne_zero_iff] at hx
  exact ⟨hx.2,hh _ hx.1⟩

variable (v : Vec (k+1)) (hv : v 0 ≠ 0)

private def inverseVar : Fin (d+k) → Poly (d+(k+1)) :=
  Fin.append (fun i => X (Fin.castAdd (k+1) i))
    (fun i => X (Fin.natAdd d i.succ) - C (v i.succ) * (X (Fin.natAdd d (0 : Fin (k+1))) * C (v 0)⁻¹))

private theorem eval_inverseVar (y : Vec (d+(k+1))) :
    (fun i => eval y (inverseVar v i)) = Fin.tail ((rotate v hv).symm y) := by
  change _ = Fin.append (HodgeSum.left y) (Fin.tail ((tilt v hv).symm (HodgeSum.right y)))
  funext i
  induction i using Fin.addCases <;> simp [inverseVar,HodgeSum.left,HodgeSum.right,Fin.tail,tilt,div_eq_mul_inv]

private theorem inv_map (ha : ∀ j, IsAlgebraic ℚ (v j)) (σ : ArithmeticAut) (y : Vec (d+(k+1))) :
    Fin.tail ((rotate v hv).symm (σ ∘ y)) = σ ∘ Fin.tail ((rotate v hv).symm y) := by
  rw [← eval_inverseVar,← eval_inverseVar]
  funext i
  induction i using Fin.addCases <;> simp [inverseVar,ArithmeticAut.fix σ (ha _)]

theorem exists_refined_equation {p : Poly (d+(k+1))} (hp : p ≠ 0) (ha : Algebraic p)
    (hv' : ∀ j, IsAlgebraic ℚ (v j)) {q : Poly (d+k)} (hq : q ≠ 0) (hb : Algebraic q) :
    ∃ s : Poly (d+(k+1)), s ≠ 0 ∧ Algebraic s ∧
      ∀ y, eval y s = eval y p * eval (Fin.tail ((rotate v hv).symm y)) q := by
  let f := aeval (inverseVar v) q
  have hf (y : Vec (d+(k+1))) : eval y f = eval (Fin.tail ((rotate v hv).symm y)) q := by
    unfold f
    rw [subst_eval,eval_inverseVar v hv]
  have hn : f ≠ 0 := by
    intro he
    apply hq
    apply MvPolynomial.funext
    intro x
    have ht := hf (rotate v hv (Fin.cons 0 x))
    rw [Homeomorph.symm_apply_apply,Fin.tail_cons,he,map_zero] at ht
    rw [map_zero]
    exact ht.symm
  refine ⟨p*f,mul_ne_zero hp hn,?_,fun y => by rw [map_mul,hf]⟩
  apply algebraic_of_covariance
  intro σ y
  rw [map_mul,map_mul,map_mul,hf,hf,inv_map v hv hv',eval_arithmetic σ _ ha,eval_arithmetic σ _ hb]

end
end ZilberPink.PathCover.PolynomialOpen
