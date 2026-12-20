import ZilberPink.PlaneComparisonProfile
import ZilberPink.GaugeLineMeromorphic
import ZilberPink.DiskGaugePair

/-!
# A horizontal comparison at infinity

The diagonal gauge calculation from PlaneConjugateScale
identifies the residue in the normalized frame. Comparison
entries have the orders prescribed by the two profiles.
-/

namespace ZilberPink.Coordinates.LogDegree.NormalSplit

open Matrix Filter PlaneVariation Fuchsian Fuchsian.DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A B F : ℂ → Mat r} {d a b : Fin r → ℤ}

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

theorem infinite (h : NormalSplit P A d) :
    ∃ A' : ℂ → Mat r, NormalAt A' 0 ∧ ∀ᶠ t in 𝓝[≠] 0, Between (atInfinity A) A' (scale d) t := by
  obtain ⟨C,ha,hu,he⟩ := h.endValue
  let T := fun t : ℂ => indices d - C t
  refine ⟨fun t => t⁻¹ • T t,⟨T,analyticAt_const.sub ha,hu,?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t hn
    rw [sub_zero,smul_smul,mul_inv_cancel₀ (show t ≠ 0 from hn),one_smul]
  have hs : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, A t⁻¹ i j = t^(1+d j-d i) * C t i j :=
    eventually_all.mpr fun i => eventually_all.mpr (he i)
  filter_upwards [self_mem_nhdsWithin,hs] with t hn he
  apply (deriv_scale d hn).congr_deriv
  rw [atInfinity_scale hn he,smul_mul_assoc,neg_smul,sub_neg_eq_add,← smul_add,← add_mul,sub_add_cancel]

private theorem between_inv {t : ℂ} (h : Between A B F t) (hn : (F t).det ≠ 0) :
    Between B A (fun z => (F z)⁻¹) t := by
  have ha := isUnit_iff_ne_zero.mpr hn
  apply (inverse_derivative h hn).congr_deriv
  simp only [mul_sub,sub_mul,neg_mul,mul_assoc,(F t).mul_nonsing_inv ha,mul_one,
    (F t).nonsing_inv_mul_cancel_left _ ha,neg_sub_neg]

theorem comparison_leading (hA : NormalSplit P A a) (hB : NormalSplit P B b) (h : Horizontal P A B F) :
    ∃ H : ℂ → Mat r, AnalyticAt ℂ H 0 ∧
      ∀ i j, Leading (fun t => F t i j) (a j-b i) (fun t => H t i j) := by
  obtain ⟨A',ha,ha'⟩ := hA.infinite
  obtain ⟨B',hb,hb'⟩ := hB.infinite
  let G := fun t => scale b t * F t⁻¹ * (scale a t)⁻¹
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℂ), Between A' B' G t := by
    filter_upwards [ha',hb',eventually_off_inv P,self_mem_nhdsWithin] with t ht hu hp hn
    have hd : Between (atInfinity A) (atInfinity B) (fun z => F z⁻¹) t := by
      unfold Between
      simpa only [Function.comp_def,atInfinity,smul_sub,smul_mul_assoc,mul_smul_comm] using
        (h _ hp).scomp t (hasDerivAt_inv hn)
    exact FilteredLine.between_mul (FilteredLine.between_mul hu hd) (between_inv ht (scale_det a hn))
  have hr := h.regular_of_logarithmicEnds hA.fitted.logarithmicEnds hB.fitted.logarithmicEnds
  have hm : MeromorphicAt G 0 :=
    meromorphic_product (meromorphic_product (mero_scale b) hr.mero_infinity) (mero_inv_scale a)
  obtain ⟨H,hH,he⟩ := removable_horizontal ha hb hh hm
  refine ⟨H,hH,fun i j => ?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht hn
  have hk : scale b t * F t⁻¹ = H t * scale a t := by
    rw [ht,show G t = scale b t * F t⁻¹ * (scale a t)⁻¹ from rfl,
      mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (scale_det a hn)),mul_one]
  have hu := congrArg (fun C : Mat r => C i j) hk
  simp only [scale,diagonal_mul,mul_diagonal] at hu
  rw [zpow_sub₀ (show t ≠ 0 from hn),div_mul_eq_mul_div]
  exact (eq_div_iff (zpow_ne_zero _ hn)).mpr (by rw [mul_comm,hu,mul_comm])

end
end ZilberPink.Coordinates.LogDegree.NormalSplit
