import ZilberPink.FineLiftBound
import ZilberPink.FineGaussian
import ZilberPink.FineDigits

/-!
# A quantitative algebraic return over one sheet

Project to the well-conditioned coordinates, round
their real and imaginary parts with a common dyadic
denominator, and adjoin the coordinates of the inverse.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

def ArithmeticCost (y : Vec n) (d h : ℕ) : Prop :=
  ∃ (J : CoeffField) (_ : NumberField J), Gaussian.field ≤ J ∧
    (∀ i, y i ∈ J) ∧ Module.finrank ℚ J ≤ d ∧
      ∀ (E : CoeffField) [NumberField E], J ≤ E → ∀ (v : Fin n → E), algebraMap E ℂ ∘ v = y →
        ∀ i, HeightLE (v i) h

namespace MaximalSystem.FineSheet

variable {N} {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ} (F : N.FineSheet a j R)

include F in
theorem exists_dyadic_sample {m b : ℕ} (h₀ : 2/(2:ℝ)^m < R)
    (hx : ∀ i, ‖x a (j i)‖ + 1 ≤ (2:ℝ)^m) (h : N.RelativeLift a j R b) :
    ∃ t ∈ ball (x a ∘ j) R,
      ArithmeticCost (F.lift t) (Module.finrank ℚ Gaussian.field * b) (b*(3*m+2)) := by
  let t := fun i => Gaussian.approx m (x a (j i))
  have ht : t ∈ ball (x a ∘ j) R := by
    rw [mem_ball,dist_comm,dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_) h₀
    exact fun i => Gaussian.approx_error m (x a (j i))
  have he := F.projects _ ht
  have hc (i) : Clear Gaussian.field (2^m) (m+1) (F.lift t (j i)) := by
    rw [show F.lift t (j i) = t i from congrFun he i]
    exact Gaussian.approx_clear _ _ (hx i)
  have hm (i) : F.lift t (j i) ∈ Gaussian.field := by
    obtain ⟨w,hw,_⟩ := hc i
    exact hw ▸ w.property
  obtain ⟨J,fJ,hJ,hp,hr,hh⟩ := h Gaussian.field (F.lift t) (F.mem_locus ht) (he.symm ▸ ht) hm
  refine ⟨t,ht,J,fJ,hJ,hp,hr,fun E fE hE v hv i => ?_⟩
  letI := fE
  have hH (k) : HeightLE (v (j k)) (m + (m+1) + m) := by
    have he : Clear E (2^m) (m+1) (v (j k):ℂ) := by
      change Clear E _ _ ((algebraMap E ℂ ∘ v) (j k))
      rw [hv]
      exact (hc k).of_le (hJ.trans hE)
    exact he.height (by positivity) le_rfl
  exact (hh E hE v hv _ hH i).mono (Nat.mul_le_mul_left b (by omega))

end MaximalSystem.FineSheet
end
end ZilberPink.Precision.Locus
