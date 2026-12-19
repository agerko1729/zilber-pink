import ZilberPink.DirichletDensity
import ZilberPink.DirichletDirections
import ZilberPink.ZVDensity

/-!
# Normalization of the matrix density

On the conformal plane the trace formula is the sum
of the two real squared speeds used for whole energy.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {r : ℕ} {H : ℂ → Mat r} {z : ℂ}

theorem hermitian_D (h : MetricGerm H z) (a : ℂ) : (D a H z).IsHermitian := by
  have he := W_hermitian h (a,0)
  simpa [W,D,bar,IsHermitian] using he

theorem pair_symmetrized (A B : Mat r) :
    trPair (A - Complex.I • B) (A + Complex.I • B) = trPair A A + trPair B B := by
  rw [show A + Complex.I • B = A - (-Complex.I) • B by rw [neg_smul,sub_neg_eq_add],
    trPair_diff,trPair_comm B A,mul_neg,Complex.I_mul_I]
  ring

theorem speed_hol (H : ℂ → Mat r) (z : ℂ) :
    speed H hol z = (H z)⁻¹ * D 1 H z - Complex.I • ((H z)⁻¹ * D Complex.I H z) := by
  simp only [speed,W,hol,Pi.mul_apply,Pi.inv_apply,Pi.add_apply,Pi.smul_apply,D,map_neg,smul_neg,
    ← sub_eq_add_neg,mul_sub,mul_smul_comm]

theorem speed_anti (H : ℂ → Mat r) (z : ℂ) :
    speed H (bar hol) z = (H z)⁻¹ * D 1 H z + Complex.I • ((H z)⁻¹ * D Complex.I H z) := by
  simp only [speed,W,bar,hol,neg_neg,Pi.mul_apply,Pi.inv_apply,Pi.add_apply,Pi.smul_apply,mul_add,mul_smul_comm]

theorem area_eq_density (h : MetricGerm H z) : (area H hol z).re = Hermitian.density H z := by
  have he (v : ℂ) : (trPair ((H z)⁻¹ * D v H z) ((H z)⁻¹ * D v H z)).re =
      cartanSq (H z) (D v H z) := by rw [cartanSq_hermitian _ _ (hermitian_D h v),pow_two,trPair]
  rw [area,current,speed_hol,speed_anti,pair_symmetrized,Complex.add_re,he,he]
  rfl

theorem density_eq_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → Mat r) (μ : E → ℂ) (v : E × E) (x : E) :
    density H μ v x =
      trPair (speed H v x - star (μ x) • speed H (bar v) x)
        (speed H (bar v) x - μ x • speed H v x) / (1 - μ x * star (μ x)) := by
  rw [trPair_diff,trPair_comm (speed H (bar v) x) (speed H v x)]
  simp only [density,deformed,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.inv_apply,Pi.one_apply,Pi.star_apply,
    area,hopf,current,div_eq_mul_inv]
  ring

theorem MetricGerm.spa {H : Point → Mat r} {t : ℂ} (h : MetricGerm H (t,z)) :
    MetricGerm (fun x => H (t,x)) z := by
  have hc : ContinuousAt (fun x => (t,x)) z := continuousAt_const.prodMk continuousAt_id
  exact ⟨h.smooth.spa,h.inverse.spa,hc.tendsto.eventually h.positive⟩

theorem density_slice {H : Point → Mat r} {t : ℂ} (h : Smooth H (t,z)) (μ : Point → ℂ) :
    density H μ (spa hol) (t,z) = density (fun x => H (t,x)) (fun x => μ (t,x)) hol z := by
  rw [density_eq_pair,density_eq_pair,bar_spa]
  simp only [speed,Pi.mul_apply,Pi.inv_apply,W_spa h]

end
end ZilberPink.Energy.Dirichlet
