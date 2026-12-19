import ZilberPink.DiskMeasurePrimeWeights
import ZilberPink.DiskMeasureValuation

/-!
# Product formula with a continuous distribution of complex embeddings
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FunctionField

variable {n : ℕ}

open MeasureTheory MeasureConstruction Filter

def arch (x : K n) (z : Vec n) : ℂ :=
  MvPolynomial.eval z (cast n (rep x).num) / MvPolynomial.eval z (cast n (rep x).den)

variable (P : Distribution n)

theorem arch_ae : ∀ᵐ z ∂P.μ, ∃ φ : K n →+* ℂ,
    (∀ x, φ x = arch x z) ∧ ∀ p, φ (incl n p) = MvPolynomial.eval z (cast n p) := by
  filter_upwards [P.ae_generic] with z hz
  let g := (MvPolynomial.eval z).comp (cast n)
  have h : Function.Injective g := by
    intro p q he
    by_contra! hn
    apply hz _ (sub_ne_zero.mpr hn)
    change g (p-q) = 0
    rw [map_sub,he,sub_self]
  let φ : K n →+* ℂ := IsFractionRing.lift h
  have he p : φ (incl n p) = MvPolynomial.eval z (cast n p) := IsFractionRing.lift_algebraMap h p
  refine ⟨φ,fun x => ?_,he⟩
  nth_rw 1 [← (rep x).eq]
  rw [map_div₀,he,he,arch]

theorem arch_measurable (x : K n) : Measurable (arch x) :=
  (MvPolynomial.continuous_eval _).measurable.div (MvPolynomial.continuous_eval _).measurable

theorem arch_log {x : K n} (hx : x ≠ 0) :
    Integrable (fun z => Real.log ‖arch x z‖) P.μ ∧
      (∫ z, Real.log ‖arch x z‖ ∂P.μ) = price P (orders x) := by
  let r := rep x
  have hp := r.nonzero hx
  have hq := r.hn
  have he : (fun z => Real.log ‖arch x z‖) =ᵐ[P.μ] fun z => logNorm r.num z - logNorm r.den z := by
    filter_upwards [P.generic _ hp,P.generic _ hq] with z hz hz'
    unfold arch
    rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hz')]
    rfl
  refine ⟨((P.logs _ hp).sub (P.logs _ hq)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub (P.logs _ hp) (P.logs _ hq),r.orders_eq hx,
    map_sub,price_divisor P hp,price_divisor P hq]

theorem product_formula {x : K n} (hx : x ≠ 0) :
    (∫ z, Real.log ‖arch x z‖ ∂P.μ) + P.infinity*Real.log (atPlace none x) +
      ∑ p ∈ (orders x).2.support, P.weight p * Real.log (atPlace (some p) x) = 0 := by
  rw [(arch_log P hx).2]
  simp only [log_atPlace _ hx]
  change ((orders x).1:ℝ)*P.infinity + finitePrice P (orders x).2 + P.infinity*(-((orders x).1:ℝ)) +
    ∑ p ∈ (orders x).2.support, P.weight p * (-((orders x).2 p:ℝ)) = 0
  have he : (∑ p ∈ (orders x).2.support, P.weight p * (-((orders x).2 p:ℝ))) =
      -(finitePrice P (orders x).2) := by
    change _ = -(∑ p ∈ (orders x).2.support, ((orders x).2 p:ℝ) * P.weight p)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he]
  ring

end FunctionField
end
end ZilberPink.Precision.DiskMoments
