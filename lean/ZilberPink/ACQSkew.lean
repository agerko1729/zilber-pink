import ZilberPink.ACQLog

/-!
# The nilpotent logarithm is skew for the polarization
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {N : Mat r}

private theorem flow_poly (hN : IsNilpotent N) (L : Mat r →ₗ[ℂ] ℂ) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, p.eval z = L (exp (z • N)) := by
  obtain ⟨n,hn⟩ := hN
  refine ⟨∑ i ∈ Finset.range n, Polynomial.C ((i.factorial:ℂ)⁻¹ * L (N^i)) * Polynomial.X ^ i,fun z => ?_⟩
  have he : exp (z • N) = ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • (z ^ i • N ^ i) := by
    rw [exp_eq_tsum ℂ]
    simp only [smul_pow]
    apply tsum_eq_sum
    intro i hi
    rw [pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi)) hn,smul_zero,smul_zero]
  rw [he,map_sum,Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,map_smul,smul_eq_mul]
    ring

private theorem flow_eq (hN : IsNilpotent N) (L R : Mat r →ₗ[ℂ] ℂ)
    (h : ∀ n : ℕ, L (exp N ^ n) = R (exp (-N) ^ n)) :
    ∀ z : ℂ, L (exp (z • N)) = R (exp (z • (-N))) := by
  obtain ⟨p,hp⟩ := flow_poly hN L
  obtain ⟨q,hq⟩ := flow_poly hN.neg R
  have he : p = q := by
    by_contra hn
    apply Set.infinite_range_of_injective (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℂ)))
    apply (Polynomial.finite_setOf_isRoot (sub_ne_zero.mpr hn)).subset
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_setOf_eq,Polynomial.IsRoot,Polynomial.eval_sub,hp,hq,Nat.cast_smul_eq_nsmul ℂ,
      Matrix.exp_nsmul,h,sub_self]
  intro z
  rw [← hp,← hq,he]

private theorem flow_deriv (L : Mat r →ₗ[ℂ] ℂ) (N : Mat r) :
    HasDerivAt (fun z : ℂ => L (exp (z • N))) (L N) 0 := by
  have he : HasDerivAt (fun z : ℂ => exp (z • N)) N 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const N (0:ℂ)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ he

theorem Shift.adjoint_flow (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) (u v : Vec r) :
    (∀ z : ℂ, pairing Q ((exp (z • N)).mulVec u) v = pairing Q u ((exp (z • (-N))).mulVec v)) ∧
    pairing Q (N.mulVec u) v = -pairing Q u (N.mulVec v) := by
  let L : Mat r →ₗ[ℂ] ℂ :=
    { toFun := fun A => pairing Q (A.mulVec u) v
      map_add' := fun A B => by simp [pairing_eq_dotProduct,add_mulVec,add_dotProduct]
      map_smul' := fun t A => by simp [pairing_eq_dotProduct,smul_mulVec,smul_dotProduct] }
  let R : Mat r →ₗ[ℂ] ℂ :=
    { toFun := fun A => pairing Q u (A.mulVec v)
      map_add' := fun A B => by simp [pairing_eq_dotProduct,add_mulVec,mulVec_add,dotProduct_add]
      map_smul' := fun t A => by simp [pairing_eq_dotProduct,smul_mulVec,mulVec_smul,dotProduct_smul] }
  have hi : exp N * exp (-N) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl N).neg_right,add_neg_cancel,exp_zero]
  have he (n : ℕ) (u v : Vec r) :
      pairing Q ((exp N ^ n).mulVec u) v = pairing Q u ((exp (-N) ^ n).mulVec v) := by
    induction n generalizing u v with
    | zero => simp
    | succ n ih =>
      have hs := h.isometry ((exp N ^ n).mulVec u) ((exp (-N)).mulVec v)
      rw [mulVec_mulVec,mulVec_mulVec,hi,one_mulVec,ih,mulVec_mulVec] at hs
      rwa [pow_succ',pow_succ]
  have he' := flow_eq hn L R (fun n => he n u v)
  have hl := flow_deriv L N
  rw [funext he'] at hl
  have eq := hl.unique (flow_deriv R (-N))
  rw [map_neg] at eq
  exact ⟨he',eq⟩

theorem Shift.adjoint_pow (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) (j : ℕ) (u v : Vec r) :
    pairing Q ((N^j).mulVec u) v = (-1:ℂ)^j * pairing Q u ((N^j).mulVec v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' N,← mulVec_mulVec,(h.adjoint_flow hn _ _).2,ih,mulVec_mulVec,
      (Commute.self_pow N j).eq,pow_succ]
    ring

end ZilberPink.Coordinates.WeightEstimate
