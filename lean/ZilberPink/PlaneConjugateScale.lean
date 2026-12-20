import ZilberPink.PlaneConjugateOrder
import ZilberPink.LogDegreeVariation

/-! The diagonal powers of the local parameter are a logarithmic gauge at infinity. -/

namespace ZilberPink.Coordinates.LogDegree

open Matrix Filter HodgeMinors PlaneVariation Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ}

def Fitted (P : Finset ℂ) (A : ℂ → Mat r) (d : Fin r → ℤ) : Prop :=
  ∀ i j, PoleDegree P (fun t => A t i j) (1+d j-d i)

theorem Presentation.fitted (D : Presentation P A d) : Fitted P A d :=
  fun i j => (D.simple i j).numerator (D.leading i j) (D.analytic i j)

theorem Fitted.conjugate (h : Fitted P A d) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (σ : ArithmeticAut) : Fitted P (Fuchsian.conjugate σ A) d :=
  fun i j => (h i j).conjugate hp σ

theorem Fitted.finite (h : Fitted P A d) {p : ℂ} (hp : p ∈ P) : LogFrameAt A p := by
  choose g ha he using fun i j => (h i j).finite hp
  let B : ℂ → Mat r := fun t i j => g i j t
  have hb : AnalyticAt ℂ B p := analytic_entries ha
  have ht := hb.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have hh := eventually_all.mpr fun i => eventually_all.mpr (he i)
  apply logFrameAt_of_bound (K := ‖B p‖ + 1)
  filter_upwards [hh,ht.filter_mono nhdsWithin_le_nhds] with t ht hu
  rw [← norm_smul,show (t-p) • A t = B t from Matrix.ext (ht)]
  exact hu.le

private theorem mero_scale (d : Fin r → ℤ) : MeromorphicAt (scale d) 0 := by
  refine meromorphic_entries fun i j => ?_
  simp only [scale,diagonal_apply]
  split_ifs
  · exact (MeromorphicAt.id 0).zpow _
  exact MeromorphicAt.const _ _

private theorem scale_det (d : Fin r → ℤ) {t : ℂ} (ht : t ≠ 0) : (scale d t).det ≠ 0 := by
  rw [scale,det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ ht

private theorem mero_inv_scale (d : Fin r → ℤ) : MeromorphicAt (fun t => (scale d t)⁻¹) 0 := by
  apply (mero_scale (-d)).congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  symm
  apply Matrix.inv_eq_right_inv
  rw [scale,scale,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  ext i
  simp only [Pi.neg_apply,_root_.zpow_neg,mul_inv_cancel₀ (zpow_ne_zero _ (show t ≠ 0 from ht))]

private theorem atInfinity_scale {B : Mat r} {t : ℂ} (ht : t ≠ 0)
    (h : ∀ i j, A t⁻¹ i j = t^(1+d j-d i) * B i j) :
    scale d t * atInfinity A t = -t⁻¹ • (B * scale d t) := by
  ext i j
  simp only [scale,atInfinity,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,h]
  rw [zpow_sub₀ ht,zpow_add₀ ht,zpow_one]
  field_simp [zpow_ne_zero _ ht]

theorem Fitted.infinite (h : Fitted P A d) : LogFrameAt (atInfinity A) 0 := by
  choose b he ha using fun i j => (h i j).leading
  let B : ℂ → Mat r := fun t i j => b i j t
  let T := fun t : ℂ => indices d - B t
  have ht : AnalyticAt ℂ T 0 := analyticAt_const.sub (analytic_entries ha)
  have hh := ht.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have hs : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, A t⁻¹ i j = t^(1+d j-d i) * B t i j :=
    eventually_all.mpr fun i => eventually_all.mpr (he i)
  refine ⟨scale d,fun t => t⁻¹ • T t,‖T 0‖+1,mero_scale d,mero_inv_scale d,?_⟩
  filter_upwards [self_mem_nhdsWithin,hs,hh.filter_mono nhdsWithin_le_nhds] with t hn he hb
  refine ⟨scale_det d hn,(deriv_scale d hn).congr_deriv ?_,?_⟩
  · rw [atInfinity_scale hn he,smul_mul_assoc,neg_smul,sub_neg_eq_add,← smul_add,← add_mul,sub_add_cancel]
  rw [sub_zero,← norm_smul,smul_smul,mul_inv_cancel₀ (show t ≠ 0 from hn),one_smul]
  exact hb.le

theorem Fitted.logarithmicEnds (h : Fitted P A d) : LogarithmicEnds P A :=
  ⟨fun _ hp => h.finite hp,h.infinite⟩

end
end ZilberPink.Coordinates.LogDegree
