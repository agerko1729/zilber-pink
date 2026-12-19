import ZilberPink.OrbitRank
import Mathlib.Algebra.Polynomial.Roots

/-!
# A square-zero direction in an algebraic matrix group
-/

namespace ZilberPink.Coordinates

open Set Filter
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} {N : Mat r}

private theorem line_eval (N : Mat r) (f : MvPolynomial (Fin r × Fin r) ℚ) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, p.eval z =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => (1 + z • N) ij.1 ij.2) f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C (algebraMap ℚ ℂ c),fun z => by simp⟩
  | add f g hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q,fun z => by rw [Polynomial.eval_add,hp,hq,MvPolynomial.eval₂_add]⟩
  | mul_X f i hf =>
    obtain ⟨p,hp⟩ := hf
    refine ⟨p * (Polynomial.C ((1 : Mat r) i.1 i.2) + Polynomial.X * Polynomial.C (N i.1 i.2)),fun z => ?_⟩
    rw [Polynomial.eval_mul,hp,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    rfl

theorem squareZero_add (h : N^2 = 0) (z w : ℂ) :
    (1 + z • N) * (1 + w • N) = 1 + (z+w) • N := by
  simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,← pow_two,h,
    smul_zero,add_zero,add_smul]
  abel

theorem squareZero_pow (h : N^2 = 0) (n : ℕ) :
    (1+N)^n = 1 + (n:ℂ) • N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_add,Nat.cast_one,← squareZero_add h,one_smul]

theorem RationalGroup.squareZero_line (hG : RationalGroup G) (hN : 1+N ∈ G) (h : N^2 = 0) (z : ℂ) :
    1 + z • N ∈ G := by
  have hn (n : ℕ) : (1+N)^n ∈ G := by
    induction n with
    | zero => simpa only [pow_zero] using hG.one_mem
    | succ n ih => rw [pow_succ]; exact hG.mul_mem _ ih _ hN
  obtain ⟨E,hE⟩ := hG.equations
  rw [hE] at hn ⊢
  constructor
  · have he : (1 + z • N) * (1 + (-z) • N) = 1 := by rw [squareZero_add h,add_neg_cancel,zero_smul,add_zero]
    have hu := congrArg Matrix.det he
    rw [Matrix.det_mul,Matrix.det_one] at hu
    exact left_ne_zero_of_mul_eq_one hu
  intro f hf
  obtain ⟨p,hp⟩ := line_eval N f
  have h₀ : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (infinite_range_of_injective (Nat.cast_injective : Function.Injective (fun n : ℕ => (n:ℂ)))).mono ?_
    rintro _ ⟨n,rfl⟩
    change p.eval (n:ℂ) = 0
    rw [hp,← squareZero_pow h]
    exact (hn n).2 _ hf
  rw [← hp,h₀,Polynomial.eval_zero]

theorem RationalGroup.squareZero_mem_lie (hG : RationalGroup G) (hN : 1+N ∈ G) (h : N^2 = 0) :
    N ∈ lie G := by
  refine ⟨fun z => 1 + z • N,by simp,Eventually.of_forall (hG.squareZero_line hN h),fun i j => ?_⟩
  change AnalyticAt ℂ (fun z => (1 : Mat r) i j + z * N i j) 0 ∧
    deriv (fun z => (1 : Mat r) i j + z * N i j) 0 = N i j
  refine ⟨analyticAt_const.add (analyticAt_id.mul analyticAt_const),?_⟩
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℂ)).mul_const (N i j)).const_add ((1 : Mat r) i j)).deriv

end
end ZilberPink.Coordinates
