import ZilberPink.InertiaEquation
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The affine and reciprocal coordinates at the ends of the sphere
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

abbrev Place := Option ℂ

namespace Place

def input : Place → ℂ → ℂ
  | none => Inv.inv
  | some p => fun t => p+t

def output : Place → ℂ → ℂ
  | none => Inv.inv
  | some p => fun z => z-p

variable (b : Place)

@[simp] theorem input_output (z : ℂ) : b.input (b.output z) = z := by
  cases b <;> simp [input,output]

@[simp] theorem output_input (t : ℂ) : b.output (b.input t) = t := by
  cases b <;> simp [input,output]

theorem analytic_input {t : ℂ} (ht : t ≠ 0) : AnalyticAt ℂ b.input t := by
  cases b
  · exact analyticAt_id.fun_inv ht
  exact analyticAt_const.fun_add analyticAt_id

theorem continuous_output {z : ℂ} (hz : b.output z ≠ 0) : ContinuousAt b.output z := by
  cases b
  · exact continuousAt_inv₀ (by simpa [output] using hz)
  exact continuousAt_id.sub continuousAt_const

def conjugate (σ : ℂ ≃+* ℂ) : Place := b.map σ

theorem input_conjugate (σ : ℂ ≃+* ℂ) (t : ℂ) :
    (b.conjugate σ).input (σ t) = σ (b.input t) := by
  cases b <;> simp [input,conjugate]

theorem avoids {A : Set ℂ} (h : A.Finite) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), b.input t ∉ A := by
  have hh := ((h.image b.output).subset (show b.output '' A \ {0} ⊆ b.output '' A from fun _ h => h.1)).isClosed.isOpen_compl
  have hz : (0:ℂ) ∈ (b.output '' A \ {0})ᶜ := by simp
  filter_upwards [(hh.eventually_mem hz).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t ht hn ha
  exact ht ⟨⟨_,ha,b.output_input t⟩,hn⟩

private def numerator : Place → Polynomial ℂ
  | none => 1
  | some p => X*(C p+X)

private theorem eval_numerator {t : ℂ} (ht : t ≠ 0) :
    b.numerator.eval t = t*b.input t := by
  cases b <;> simp [numerator,input,ht]

theorem clears (p : Polynomial ℂ) :
    ∃ (q : Polynomial ℂ) (K : ℕ), ∀ t ≠ 0, q.eval t = t^K*p.eval (b.input t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,n,hu⟩ := hp
    obtain ⟨v,m,hv⟩ := hq
    refine ⟨X^m*u+X^n*v,n+m,fun t ht => ?_⟩
    simp only [eval_add,eval_mul,eval_pow,eval_X,hu t ht,hv t ht,pow_add]
    ring
  | monomial i a =>
    refine ⟨C a*b.numerator^i,i,fun t ht => ?_⟩
    rw [eval_mul,eval_pow,eval_C,b.eval_numerator ht,eval_monomial,mul_pow]
    ring

theorem norm_scaled : ∃ B : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖t‖*(1+‖b.input t‖) ≤ B := by
  refine ⟨1 + ‖b.numerator.eval 0‖,?_⟩
  have hh : ContinuousAt (fun t : ℂ => ‖t‖ + ‖b.numerator.eval t‖) 0 :=
    continuousAt_id.norm.add b.numerator.continuous.continuousAt.norm
  have he : ‖(0:ℂ)‖ + ‖b.numerator.eval 0‖ < 1 + ‖b.numerator.eval 0‖ := by simp
  filter_upwards [(hh.eventually_lt continuousAt_const he).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hn
  rw [b.eval_numerator hn,norm_mul] at ht
  linarith

end Place

end
end ZilberPink.RiemannCover.Inertia
