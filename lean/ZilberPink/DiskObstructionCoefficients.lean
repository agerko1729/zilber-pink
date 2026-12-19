import ZilberPink.DiskObstructionBox
import ZilberPink.DiskObstructionCircle

/-!
# Cauchy bounds for multivariate coefficients
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates Separation

variable {n : ℕ}

theorem coeff_eval (f : JetRing (n+1)) (i : ℕ) (t : Vec n) :
    MvPolynomial.eval t ((MvPolynomial.finSuccEquiv ℂ n f).coeff i) = (specializeHead f t).coeff i :=
  (coeff_map _ _).symm

theorem coeff_unit {n : ℕ} (f : JetRing n) {A : ℝ}
    (h : ∀ x ∈ box 0 1, ‖MvPolynomial.eval x f‖ ≤ A) (e : Fin n →₀ ℕ) : ‖f.coeff e‖ ≤ A := by
  induction n with
  | zero =>
    rw [show e = 0 from Subsingleton.elim _ _]
    have he := h 0 (by simp [box])
    rw [MvPolynomial.eval_zero] at he
    exact he
  | succ n ih =>
    rw [← Finsupp.cons_tail e,← MvPolynomial.finSuccEquiv_coeff_coeff]
    refine ih _ (fun x hx => ?_) _
    rw [coeff_eval]
    refine coeff_circle (fun z hz => ?_) _
    rw [specializeHead,← MvPolynomial.eval_eq_eval_mv_eval']
    exact h _ (box_cons (by simpa using hz) hx)

theorem coeff_le_size (f : JetRing n) (e : Fin n →₀ ℕ) : ‖f.coeff e‖ ≤ size f 0 1 :=
  coeff_unit f (fun _ hx => le_size f zero_le_one hx) e

abbrev ZPoly (n : ℕ) := MvPolynomial (Fin n) ℤ

def cast (n : ℕ) : ZPoly n →+* JetRing n := MvPolynomial.map (Int.castRingHom ℂ)

@[simp] theorem cast_degree (p : ZPoly n) : ((cast n) p).totalDegree = p.totalDegree := by
  unfold cast MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)]

@[simp] theorem cast_coeff (p : ZPoly n) (e : Fin n →₀ ℕ) : ((cast n) p).coeff e = ((p.coeff e:ℤ):ℂ) := by
  rw [cast,MvPolynomial.coeff_map]
  rfl

theorem one_le_size {p : ZPoly n} (hp : p ≠ 0) : 1 ≤ size (cast n p) 0 1 := by
  obtain ⟨e,he⟩ : ∃ e, p.coeff e ≠ 0 := by
    by_contra! h
    exact hp (by ext e; simp [h])
  exact (LineApprox.int_norm he).trans (by simpa only [cast_coeff] using coeff_le_size (cast n p) e)

theorem cast_eq_zero {p : ZPoly n} : cast n p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  ext e
  have hh : ((cast n) p).coeff e = 0 := by rw [h,MvPolynomial.coeff_zero]
  simpa using hh

theorem eval_upper {p : Polynomial ℂ} {B A : ℝ} (hB : 1 ≤ B) (h : ∀ i, ‖p.coeff i‖ ≤ A)
    {z : ℂ} (hz : ‖z‖ ≤ B) {d : ℕ} (hd : p.natDegree ≤ d) :
    ‖p.eval z‖ ≤ (2*B)^d*A := by
  have hA := (norm_nonneg _).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  calc
    _ ≤ ∑ i ∈ Finset.range (d+1), ‖p.coeff i*z^i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (d+1), A*B^d := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul,norm_pow]
      exact mul_le_mul (h i) ((pow_le_pow_left₀ (norm_nonneg _) hz i).trans
        (pow_le_pow_right₀ hB (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (by positivity) hA
    _ = (d+1:ℕ)*(A*B^d) := by simp
    _ ≤ (2:ℝ)^d*(A*B^d) := mul_le_mul_of_nonneg_right (by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=d))) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end
end ZilberPink.Precision.DiskObstruction
