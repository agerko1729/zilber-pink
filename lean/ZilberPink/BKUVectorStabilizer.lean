import ZilberPink.BKUVectorLocal
import ZilberPink.CommonScalar

/-!
# An integral line detector for the stabilizer of a vector

The trivial coordinate can be set equal to one. It forces
the multiplier of the resulting line to be one.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open Matrix
noncomputable section

variable {r m k : ℕ}

private theorem empty_row (T : Mat r) (v : Word r m k → ℂ) :
    (rho m k T).mulVec v (emptyWord r m k) = v (emptyWord r m k) := by
  let s := emptyWord r m k
  have e (x : Word r m k) : rho m k T s x = rho m k 1 s x := by
    unfold rho Plucker.power
    apply Finset.prod_congr rfl
    intro l _
    unfold Stack.block
    split
    · apply Finset.prod_congr rfl
      intro j _
      change pad T none ((x l).1 j) = pad 1 none ((x l).1 j)
      cases (x l).1 j <;> rfl
    · rfl
  change dotProduct (rho m k T s) v = _
  rw [funext e,rho_one]
  exact congrFun (one_mulVec v) s

variable (v : Word r m k → ℤ)

def stabilizer : Set (Mat r) :=
  {T | T.det ≠ 0 ∧ (rho m k T).mulVec (integralLift v ℂ) = integralLift v ℂ}

private def normalized : Word r m k → ℂ :=
  integralLift v ℂ + (1-(v (emptyWord r m k):ℂ)) • Pi.single (emptyWord r m k) 1

private theorem normalized_empty : normalized v (emptyWord r m k) = 1 := by
  simp [normalized,integralLift]

private theorem normalized_eq {i : Word r m k} (hi : i ≠ emptyWord r m k) :
    normalized v i = v i := by simp [normalized,integralLift,hi]

private theorem normalized_displacement (T : Mat r) :
    (rho m k T).mulVec (normalized v) - normalized v =
      (rho m k T).mulVec (integralLift v ℂ) - integralLift v ℂ := by
  rw [normalized,mulVec_add,mulVec_smul,emptyColumn]
  abel

def vectorDetector : LineDetector (stabilizer v) where
  m := m
  k := k
  v := normalized v
  ne := by
    intro h
    have := normalized_empty v
    rw [h,Pi.zero_apply] at this
    exact zero_ne_one this
  integral := by
    intro i
    by_cases hi : i = emptyWord r m k
    · subst i
      exact ⟨1,by simp only [Int.cast_one,normalized_empty]⟩
    exact ⟨v i,(normalized_eq v hi).symm⟩
  detects T := by
    have he : (rho m k T).mulVec (normalized v) = normalized v ↔
        (rho m k T).mulVec (integralLift v ℂ) = integralLift v ℂ := by
      rw [← sub_eq_zero,normalized_displacement,sub_eq_zero]
    constructor
    · rintro ⟨hd,hv⟩
      exact ⟨hd,1,one_ne_zero,(he.mpr hv).trans (one_smul _ _).symm⟩
    rintro ⟨hd,c,_,hc⟩
    have eq := congrFun hc (emptyWord r m k)
    rw [empty_row,Pi.smul_apply,smul_eq_mul,normalized_empty,mul_one] at eq
    rw [← eq,one_smul] at hc
    exact ⟨hd,he.mp hc⟩

theorem rational_stabilizer : RationalGroup (stabilizer v) := by
  let D := vectorDetector v
  have h := rational_common_scalar (fun _ : Fin 1 => D.v) (fun _ => D.integral)
  convert h using 1
  ext T
  simp only [D.detects,Set.mem_setOf_eq,forall_const]

theorem lie_stabilizer_of_deriv {X : Mat r}
    (h : ∀ i, HasDerivAt (fun t => (rho m k (expFlow X t)).mulVec (integralLift v ℂ) i - (v i:ℂ)) 0 0) :
    X ∈ lieSpace (rational_stabilizer v) := by
  apply ((vectorDetector v).mem_lieSpace_iff _ X).mpr
  refine ⟨0,fun i => ?_⟩
  change HasDerivAt (fun t => (rho m k (expFlow X t)).mulVec (normalized v) i) (0 * normalized v i) 0
  have he (t : ℝ) : (rho m k (expFlow X t)).mulVec (normalized v) i =
      ((rho m k (expFlow X t)).mulVec (integralLift v ℂ) i - (v i:ℂ)) + normalized v i :=
    sub_eq_iff_eq_add.mp (congrFun (normalized_displacement v _) i)
  simp only [he,zero_mul]
  exact (h i).add_const _

theorem bounded_stabilizer (r m k : ℕ) :
    ∃ N : ℕ, ∀ (h : ℕ) (v : Word r m k → ℤ), (∀ i, |v i| ≤ (2:ℤ)^h) →
      PadicLie.LieBound (rational_stabilizer v) (2^((1+h)*N)) := by
  obtain ⟨C,d,_,hh⟩ := uniform_integral_lie_basis r m k
  obtain ⟨N,hN⟩ := Legendre.CM.absorb_constant C d
  refine ⟨N,fun h v hv => ?_⟩
  have hv' : ∀ i, ‖(vectorDetector v).v i‖ ≤ (2:ℝ)^h := by
    intro i
    change ‖normalized v i‖ ≤ _
    by_cases hi : i = emptyWord r m k
    · rw [hi,normalized_empty,norm_one]; exact one_le_pow₀ (by norm_num)
    rw [normalized_eq v hi,Complex.norm_intCast]
    exact_mod_cast hv i
  obtain ⟨l,_,T,_,hs,ht⟩ := hh (rational_stabilizer v) (vectorDetector v) le_rfl le_rfl _ (by positivity) hv'
  have hb : 1 ≤ (2:ℕ)^h := one_le_pow₀ (by decide)
  have hm : 1+2^h ≤ (2:ℕ)^(1+h) := by rw [pow_add,pow_one]; omega
  refine ⟨l,T,hs,fun i j t => ?_⟩
  rw [pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left hm _)
  apply hN (by omega)
  have he : ‖(T i j t:ℂ)‖ = ((T i j t).natAbs:ℝ) := by simp
  simpa only [he,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using ht i j t

end
end ZilberPink.Coordinates.Tensor.BKUDetector
