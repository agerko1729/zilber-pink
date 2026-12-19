import ZilberPink.DiskObstructionReduction

/-!
# A common Gaussian integral normalization of the coefficients
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates Separation
variable {n m : ℕ} {p : JetRing n}

def HasProjectiveBound (p : JetRing n) (H : ℝ) : Prop :=
  ∃ (c : ℂ) (f g : ZPoly n), c ≠ 0 ∧
    MvPolynomial.C c * p = cast n f + MvPolynomial.C Complex.I * cast n g ∧
    ∀ e, ‖c * p.coeff e‖ ≤ Real.exp H

theorem scaled_degree (c : ℂ) (p : JetRing n) : (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem map_conj_degree (p : JetRing n) : (p.map (starRingEnd ℂ)).totalDegree = p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ (starRingEnd ℂ).injective]

theorem norm_poly (f g : ZPoly n) (hp : p = cast n f + MvPolynomial.C Complex.I * cast n g) :
    cast n (f^2 + g^2) = p * p.map (starRingEnd ℂ) := by
  have hh (p : ZPoly n) : (cast n p).map (starRingEnd ℂ) = cast n p := by
    ext e
    rw [MvPolynomial.coeff_map,cast_coeff,map_intCast]
  have hi : (MvPolynomial.C Complex.I : JetRing n)^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  rw [hp,map_add,map_pow,map_pow,map_add,map_mul,MvPolynomial.map_C,hh,hh,Complex.conj_I,map_neg]
  linear_combination (cast n g)^2 * hi

theorem size_from_coeff {A B : ℝ} (hb : 0 ≤ B) (hd : p.totalDegree ≤ m)
    (hc : ∀ e, ‖p.coeff e‖ ≤ Real.exp ((m:ℝ)*A))
    {x : Vec n} (hx : ∀ i, ‖x i‖ ≤ Real.exp B) :
    ‖MvPolynomial.eval x p‖ ≤ Real.exp ((m:ℝ)*((n:ℝ)+A+B)) := by
  have h₀ := Real.one_le_exp_iff.mpr hb
  have he := (polynomial_eval_bounds p (y:=0) (E:=Real.exp B) h₀ (Real.exp_nonneg _) (Real.exp_nonneg _) hc hx
    (by simpa using (show ∀ _ : Fin n, 1 ≤ Real.exp B from fun _ => h₀)) (by simpa using hx)).1
  rw [Fintype.card_fin] at he
  refine he.trans ?_
  calc
    _ ≤ (Real.exp (m:ℝ))^n * (Real.exp ((m:ℝ)*A) * (Real.exp B)^m) := by
      gcongr
      exact (add_le_add_left (Nat.cast_le.mpr hd) _).trans (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]; congr 1; ring

end
end ZilberPink.Precision.DiskObstruction
