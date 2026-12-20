import ZilberPink.RiemannArithmeticLoops
import ZilberPink.AAICompletion

/-! Clearing poles in coordinates pulled back along a rational function on punctured planes. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

structure PlaneFunction (P Q : Finset ℂ) where
  a : Polynomial ℂ
  b : Polynomial ℂ
  nonzero : ∀ z ∉ P, b.eval z ≠ 0
  avoids : ∀ z ∉ P, a.eval z / b.eval z ∉ Q

namespace PlaneFunction
variable {P Q : Finset ℂ} (F : PlaneFunction P Q)

def val (z : ℂ) : ℂ := F.a.eval z / F.b.eval z

theorem analytic {z : ℂ} (hz : z ∉ P) : AnalyticAt ℂ F.val z :=
  (analyticAt_id.aeval_polynomial F.a).div (analyticAt_id.aeval_polynomial F.b) (F.nonzero z hz)

def map : C(punctured P,punctured Q) :=
  ⟨fun z => ⟨F.val z.val,F.avoids z.val z.property⟩,
    (continuous_iff_continuousAt.mpr fun z =>
      (F.analytic z.property).continuousAt.comp continuous_subtype_val.continuousAt).subtype_mk _⟩

def loops (x : punctured P) : Loops x →* Loops (F.map x) := FundamentalGroup.map F.map x
def completed (x : punctured P) : Completed x →* Completed (F.map x) := Trace.completedMap (F.loops x)

def Fixed (σ : ℂ ≃+* ℂ) : Prop :=
  (∀ z, F.a.eval (σ z) = σ (F.a.eval z)) ∧ ∀ z, F.b.eval (σ z) = σ (F.b.eval z)

theorem Fixed.val {σ : ℂ ≃+* ℂ} (h : F.Fixed σ) (z : ℂ) : F.val (σ z) = σ (F.val z) := by
  rw [PlaneFunction.val,PlaneFunction.val,h.1,h.2,map_div₀]

theorem Fixed.symm {σ : ℂ ≃+* ℂ} (h : F.Fixed σ) : F.Fixed σ.symm :=
  ⟨fun z => σ.injective (by rw [σ.apply_symm_apply,←h.1,σ.apply_symm_apply]),
    fun z => σ.injective (by rw [σ.apply_symm_apply,←h.2,σ.apply_symm_apply])⟩

private theorem polynomial_grows (p : Polynomial ℂ) : Grows id p.eval := by
  induction p using Polynomial.induction_on with
  | C c => simpa only [Polynomial.eval_C] using Grows.const id c
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a ih =>
    simpa only [pow_succ,←mul_assoc,Polynomial.eval_mul,Polynomial.eval_X,id_eq] using ih.mul (Grows.coord id)

theorem growth {X : Type} {z : X → ℂ} (hz : ∀ x, z x ∉ P) {f : X → ℂ} (h : Grows (F.val ∘ z) f) :
    ∀ᶠ N : ℕ in atTop, Grows z (fun x => (F.b.eval (z x))^N * f x) := by
  obtain ⟨C,n,hC,h⟩ := h
  obtain ⟨A,d,hA,ha⟩ := polynomial_grows F.a
  obtain ⟨B,e,hB,hb⟩ := polynomial_grows F.b
  filter_upwards [eventually_ge_atTop n] with N hN
  refine ⟨C * (A+B)^N,(d+e)*N,by positivity,fun x => ?_⟩
  have hh : 1 ≤ 1+‖z x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have he : ‖F.b.eval (z x)‖ * (1+‖F.val (z x)‖) ≤ (A+B)*(1+‖z x‖)^(d+e) := by
    rw [val,norm_div,mul_add,mul_one,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (F.nonzero _ (hz x))),add_mul,add_comm]
    exact add_le_add ((ha _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by omega)) hA))
      ((hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by omega)) hB))
  have hv : ‖f x‖ ≤ C * (1+‖F.val (z x)‖)^N :=
    (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hN) hC)
  rw [norm_mul,norm_pow,pow_mul,mul_assoc,←mul_pow]
  calc
    _ ≤ C * (‖F.b.eval (z x)‖ * (1+‖F.val (z x)‖))^N := by
      rw [mul_pow,mul_left_comm]; exact mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he N) hC

end PlaneFunction

end
end ZilberPink.RiemannCover
