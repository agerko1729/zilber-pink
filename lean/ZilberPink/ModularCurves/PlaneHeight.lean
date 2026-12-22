import ZilberPink.ModularCurves.Interpolation
import ZilberPink.ModularCurves.Matches
import ZilberPink.ModularCurves.BivariateHeight

/-!
# A height gap on a plane curve of unequal bidegree

An interpolation identity represents a high power of the second
coordinate by a quotient of small bidegree. The two coordinates
therefore cannot have large, nearly equal heights. The proof
excludes only the finite intersection with the denominator locus.
-/

namespace ZilberPink.IncidenceCount.Plane
open Polynomial Precision.LineApprox
noncomputable section
private theorem eval_eq (R : Polynomial (Polynomial ℂ)) (x y : ℂ) :
    (R.map (evalRingHom x)).eval y = PlaneZeros.eval R x y := by
  simp [PlaneZeros.eval,PlaneZeros.specialize]

private theorem from_comparison (m a : ℕ) (L x y : ℝ)
    (h : ((m+a+1:ℕ):ℝ)*y ≤ a*y+m*x+L) :
    x+y ≤ (2*m+1+2*|L|)*(1+|y-x|) := by
  have he : x-y ≤ |y-x| := by rw [abs_sub_comm];exact le_abs_self _
  have hm := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)
  push_cast at h
  nlinarith only [h,he,hm,le_abs_self L,Nat.cast_nonneg (α:=ℝ) m,
    mul_nonneg (abs_nonneg L) (abs_nonneg (y-x))]

/-- The two projection degrees differ. The outer degree is larger.
Swap coordinates to use the result in the opposite orientation. -/
theorem gap (R : Polynomial (Polynomial ℂ)) (hr : Irreducible R)
    (hi : ∀ i, (R.coeff i).natDegree < R.natDegree) :
    HeightGap.On (fun x y => PlaneZeros.eval R x y = 0) := by
  have hb : 0 < R.natDegree := (Nat.zero_le _).trans_lt (hi 0)
  let a := R.natDegree-1
  have ha : R.natDegree = a+1 := by unfold a;omega
  obtain ⟨m,P,Q,T,hP,hQ,hp,hq,hn,he⟩ := interpolate R a ha
    (fun i => Nat.lt_succ_iff.mp ((hi i).trans_eq ha))
  obtain ⟨L,hL⟩ := bivariate_height_complex P Q a m hP hQ hp hq
  have hf := PlaneZeros.finite (K:=ℂ) hr hb hn (show Q.natDegree < R.natDegree by omega)
  refine ⟨2*m+1+2*|L|,by positivity,_,hf,?_⟩
  rintro x y _ _ hz hx K _ s t rfl rfl
  have hv : PlaneZeros.eval Q (s:ℂ) (t:ℂ) ≠ 0 := fun hv => hx ⟨hz,hv⟩
  have he' := congrArg (fun U => PlaneZeros.eval U (s:ℂ) (t:ℂ)) he
  simp only [PlaneZeros.eval,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    eval_sub,eval_mul,eval_pow,eval_X] at he'
  change PlaneZeros.eval P (s:ℂ) (t:ℂ) - (t:ℂ)^(m+a+1)*PlaneZeros.eval Q (s:ℂ) (t:ℂ) =
    PlaneZeros.eval R (s:ℂ) (t:ℂ)*_ at he'
  rw [hz,zero_mul] at he'
  have h := hL K t s (t^(m+a+1)) (by rw [eval_eq];exact hv) (by
    rw [eval_eq,eval_eq,eq_div_iff hv]
    exact (sub_eq_zero.mp he').symm)
  have hw : absoluteHeight (t^(m+a+1)) = ((m+a+1:ℕ):ℝ)*absoluteHeight t := by
    rw [absoluteHeight,Height.logHeight₁_pow,mul_div_assoc,absoluteHeight]
  rw [hw] at h
  exact from_comparison m a L _ _ h

end
end ZilberPink.IncidenceCount.Plane
