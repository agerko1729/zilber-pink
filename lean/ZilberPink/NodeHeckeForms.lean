import ZilberPink.CMMatrices
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.Discriminant
import ZilberPink.CMExplicitInvariant
import ZilberPink.CMRemainder

/-!
# Level-one modular forms in the Legendre parameter

The modular discriminant and the Eisenstein series of weight six
use the square of the Legendre nome as their expansion parameter.
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

open UpperHalfPlane ModularGroup MatrixGroups ModularForm ModularFormClass SlashInvariantFormClass EisensteinSeries CongruenceSubgroup

def q (z : ℂ) := Delta.nome z ^ 2

theorem q_eq (z : ℂ) : q z = Periodic.qParam 1 z := by
  rw [q,Delta.nome,← Complex.exp_nat_mul,Periodic.qParam]
  congr 1
  push_cast
  ring

theorem q_ne (z : ℂ) : q z ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)

theorem q_limit : Tendsto q cusp (𝓝 0) := by
  have he (z : ℂ) : Q 1 z = Delta.nome z := by simpa using Delta.Q_pow Nat.zero_lt_one z
  simpa only [he,zero_pow two_ne_zero] using (Q_limit Nat.zero_lt_one).pow 2

def lift (f : ℍ → ℂ) (z : ℂ) : ℂ := f (ofComplex z)

section
variable {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [inst : ModularFormClass F 𝒮ℒ k] (f : F)
include inst

theorem lift_analytic {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ (lift f) z := by
  have h : DifferentiableOn ℂ (lift f) {t : ℂ | 0 < t.im} :=
    fun t ht => (mdifferentiableAt_iff.mp (holo f ⟨t,ht⟩)).differentiableWithinAt
  exact h.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)

theorem lift_action (g : SL(2,ℤ)) {z : ℂ} (hz : 0 < z.im) :
    lift f (frac g z) = row g z 1 ^ k * lift f z := by
  have : SlashInvariantFormClass F Γ(1) k := Gamma_one_coe_eq_SL ▸ (inferInstance : SlashInvariantFormClass F 𝒮ℒ k)
  let t : ℍ := ⟨z,hz⟩
  have he := SlashInvariantForm.slash_action_eqn_SL'' f (mem_Gamma_one g) t
  have hr : denom g t = row g z 1 := by simp [denom,row,t]
  rw [hr] at he
  change lift f (frac g t) = _ * lift f t
  rw [frac_smul]
  simpa [lift] using he

theorem lift_q {z : ℂ} (hz : 0 < z.im) : lift f z = cuspFunction 1 f (q z) := by
  rw [q_eq,lift,ofComplex_apply_of_im_pos hz]
  exact (eq_cuspFunction ⟨z,hz⟩ one_ne_zero (periodic_comp_ofComplex f one_mem_strictPeriods_SL)).symm

end

def eisen := lift E₆
def disc := lift CuspForm.discriminant
def eisenQ := cuspFunction 1 E₆
def discQ := cuspFunction 1 CuspForm.discriminant

theorem eisenQ_analytic : AnalyticAt ℂ eisenQ 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL

theorem discQ_analytic : AnalyticAt ℂ discQ 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

theorem eisenQ_zero : eisenQ 0 = 1 := by
  have he := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) ⟨3,rfl⟩
  simpa [qExpansion_coeff,eisenQ] using he

theorem discQ_zero : discQ 0 = 0 :=
  CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

theorem discQ_deriv : deriv discQ 0 = 1 := by
  have he := ModularForm.discriminant_qExpansion_coeff_one
  simpa [qExpansion_coeff,discQ] using he

theorem disc_ne {z : ℂ} (hz : 0 < z.im) : disc z ≠ 0 := by
  rw [disc,lift,ofComplex_apply_of_im_pos hz]
  exact ModularForm.discriminant_ne_zero _

theorem disc_action (g : SL(2,ℤ)) {z : ℂ} (hz : 0 < z.im) :
    disc (frac g z) = row g z 1 ^ 12 * disc z := lift_action CuspForm.discriminant g hz

theorem eisen_action (g : SL(2,ℤ)) {z : ℂ} (hz : 0 < z.im) :
    eisen (frac g z) = row g z 1 ^ 6 * eisen z := lift_action E₆ g hz

theorem modular_of_action {f : ℂ → ℂ} (han : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ f z)
    (he : ∀ (g : SL(2,ℤ)) (z : ℂ), 0 < z.im → f (frac g z) = f z) : Modular f := by
  have hu (g : SL(2,ℤ)) (z : ℍ) : f (↑(g • z)) = f z := by rw [← frac_smul,he g z z.im_pos]
  refine ⟨han,fun z hz => ?_,fun z hz => ?_⟩
  · have hs := hu ModularGroup.S ⟨z,hz⟩
    rw [modular_S_smul] at hs
    simpa [neg_div] using hs
  · have ht := hu ModularGroup.T ⟨z,hz⟩
    rw [modular_T_smul] at ht
    simpa [add_comm] using ht

end
end ZilberPink.Legendre.CM.Node
