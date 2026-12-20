import ZilberPink.LinearDetector

/-!
# The linear equations for the stabilizer of an integral tensor line

The vector need not determine the whole point group. Its line
stabilizer is rational, and its Lie algebra is given by the
infinitesimal line condition.
-/

namespace ZilberPink.Coordinates.PointSeparator

open Set Tensor
noncomputable section
variable {r m k : ℕ} {v : Word r m k → ℂ}

def stabilizer (v : Word r m k → ℂ) : Set (Mat r) :=
  {T | T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho m k T).mulVec v = c • v}

def detector (hi : IntegralVec v) (hn : v ≠ 0) : LineDetector (stabilizer v) :=
  ⟨m,k,v,hi,hn,fun _ => Iff.rfl⟩

private abbrev Poly (r : ℕ) := MvPolynomial (Fin r × Fin r) ℚ

private def var : Option (Fin r) → Option (Fin r) → Poly r
  | none, none => 1
  | some i, some j => MvPolynomial.X (i,j)
  | _, _ => 0

private def eval (T : Mat r) := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : Fin r × Fin r => T ij.1 ij.2)

private theorem eval_var (T : Mat r) (i j : Option (Fin r)) : eval T (var i j) = pad T i j := by
  cases i <;> cases j <;> simp [eval,var,pad]

private def coeff (s t : Word r m k) : Poly r :=
  ∏ i, if (s i).2 = (t i).2 then ∏ j, var ((s i).1 j) ((t i).1 j) else 0

private theorem eval_coeff (T : Mat r) (s t : Word r m k) : eval T (coeff s t) = rho m k T s t := by
  simp only [coeff,map_prod,rho,Plucker.power,Stack.block,act]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : (s i).2 = (t i).2
  · simp only [if_pos h,map_prod,eval_var]
  simp only [if_neg h,map_zero]

private theorem recover (T : Mat r) (ht : T.det ≠ 0) (v : Word r m k → ℂ) :
    (rho m k T⁻¹).mulVec ((rho m k T).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec,← rho_mul,T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ht),rho_one,Matrix.one_mulVec]

theorem rational_stabilizer (hi : IntegralVec v) (hn : v ≠ 0) : RationalGroup (stabilizer v) := by
  classical
  refine ⟨?_,⟨by simp,1,one_ne_zero,by simp⟩,?_,?_⟩
  · choose a ha using hi
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hn
    change v s ≠ 0 at hs
    let p (t : Word r m k) : Poly r := ∑ j, coeff t j * (a j : Poly r)
    have he (T : Mat r) (t : Word r m k) : eval T (p t) = (rho m k T).mulVec v t := by
      simp only [p,map_sum,map_mul,eval_coeff,map_intCast,ha,Matrix.mulVec,dotProduct]
    let f (t : Word r m k) := p t * (a s : Poly r) - p s * (a t : Poly r)
    have hf (T : Mat r) (t : Word r m k) :
        eval T (f t) = 0 ↔ (rho m k T).mulVec v t * v s = (rho m k T).mulVec v s * v t := by
      simp only [f,map_sub,map_mul,map_intCast,he,ha,sub_eq_zero]
    refine ⟨range f,Set.ext fun T => ?_⟩
    constructor
    · rintro ⟨ht,c,_,hc⟩
      refine ⟨ht,?_⟩
      rintro _ ⟨j,rfl⟩
      apply (hf T j).mpr
      rw [hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_right_comm]
    rintro ⟨ht,hf'⟩
    let c := (rho m k T).mulVec v s / v s
    have hc : (rho m k T).mulVec v = c • v := by
      funext j
      change _ = _ / v s * _
      rw [div_mul_eq_mul_div,eq_div_iff hs]
      exact (hf T j).mp (hf' _ (mem_range_self _))
    refine ⟨ht,c,?_,hc⟩
    intro h
    have hh := recover T ht v
    rw [hc,h,zero_smul,Matrix.mulVec_zero] at hh
    exact hn hh.symm
  · rintro T ⟨ht,c,hc,h⟩ U ⟨hu,d,hd,h'⟩
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero ht hu,d*c,mul_ne_zero hd hc,?_⟩
    rw [rho_mul,← Matrix.mulVec_mulVec,h',Matrix.mulVec_smul,h,smul_smul]
  rintro T ⟨ht,c,hc,h⟩
  have hu := isUnit_iff_ne_zero.mpr ht
  refine ⟨T⁻¹,⟨(T.isUnit_nonsing_inv_det hu).ne_zero,c⁻¹,inv_ne_zero hc,?_⟩,T.mul_nonsing_inv hu,T.nonsing_inv_mul hu⟩
  have hh := recover T ht v
  rw [h,Matrix.mulVec_smul] at hh
  exact (inv_smul_smul₀ hc _).symm.trans (congrArg (fun x => c⁻¹ • x) hh)

/-- Solutions of homogeneous linear equations in the matrix and a scalar. -/
def directions (v : Word r m k → ℂ) : Submodule ℂ (Mat r) :=
  Submodule.span ℂ {T : Mat r | ∃ c : ℂ, ∀ i, HasDerivAt
    (fun t => (rho m k (expFlow T t)).mulVec v i) (c * v i) 0}

theorem directions_eq {G : Set (Mat r)} (hG : RationalGroup G) (D : LineDetector G) :
    directions D.v = lieSpace hG := by
  unfold directions
  rw [show {T : Mat r | ∃ c : ℂ, ∀ i, HasDerivAt
    (fun t => (rho D.m D.k (expFlow T t)).mulVec D.v i) (c * D.v i) 0} = (lieSpace hG : Set (Mat r))
    from Set.ext fun T => (D.mem_lieSpace_iff hG T).symm,Submodule.span_eq]

end
end ZilberPink.Coordinates.PointSeparator
