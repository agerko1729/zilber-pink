import ZilberPink.DirichletWeightedSign
import ZilberPink.DirichletWeightedApprox
import ZilberPink.DirichletWeightedLaplacian

/-!
# The weak reciprocal inequality from local mesh comparisons
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Set Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {U : Set ℂ} {e : ℂ → ℝ}

theorem distribution_of_steps (ho : IsOpen U) (he : ContinuousOn e U) (he0 : ∀ x ∈ U, 0 ≤ e x)
    (h : ∀ K, IsCompact K → K ⊆ U → ∀ c, ApproxSteps K e c) : Distribution U e := by
  intro c f hf hc ht hn
  rcases (tsupport f).eq_empty_or_nonempty with h0 | h0
  · have hv (y : ℂ) : operator (-c) f y = 0 := operator_zero _ (by simp only [h0,mem_empty_iff_false,not_false_eq_true])
    simp only [hv,zero_mul,integral_zero,le_refl]
  obtain ⟨s,hs,hU⟩ := hc.exists_cthickening_subset_open ho ht
  let V := cthickening s (tsupport f)
  have hV : IsCompact V := hc.cthickening
  obtain ⟨p,hp,hd,hp0⟩ : ∃ p : ℂ → ℝ, support p = thickening s (tsupport f) ∧
      ContDiff ℝ ∞ p ∧ range p ⊆ Icc 0 1 := isOpen_thickening.exists_contDiff_support_eq
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn h0 hd.continuous.continuousOn
  have hpos : 0 < p x := lt_of_le_of_ne (hp0 (mem_range_self x)).1
    (show p x ≠ 0 from hp.symm.subset (self_subset_thickening hs _ hx)).symm
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (contDiff_operator hf (-c)).continuous.continuousOn
  let a := |C| / p x
  have ha : 0 ≤ a := div_nonneg (abs_nonneg _) hpos.le
  let q := fun y => a*p y
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul hd
  have hq0 (y : ℂ) : 0 ≤ q y := mul_nonneg ha (hp0 (mem_range_self y)).1
  have hqf (y : ℂ) : operator (-c) f y ≤ q y := by
    by_cases hy : y ∈ tsupport f
    · have hv : |operator (-c) f y| ≤ |C| := (hC y hy).trans (le_abs_self C)
      have hh : a * p x = |C| := div_mul_cancel₀ _ hpos.ne'
      exact (le_abs_self _).trans (hv.trans (hh.symm.le.trans (mul_le_mul_of_nonneg_left (hmin hy) ha)))
    rw [operator_zero _ hy]
    exact hq0 y
  have hsub : tsupport q ⊆ V := by
    refine closure_minimal (fun y hy => ?_) hV.isClosed
    apply thickening_subset_cthickening _ _
    rw [← hp]
    exact right_ne_zero_of_mul hy
  obtain ⟨r,hr,hrU⟩ := hV.exists_cthickening_subset_open ho hU
  let K := cthickening r V
  have hk : IsCompact K := hV.cthickening
  have hfk : cthickening r (tsupport f) ⊆ K := cthickening_subset_of_subset r (self_subset_cthickening _)
  have hqk : cthickening r (tsupport q) ⊆ K := cthickening_subset_of_subset r hsub
  have ht' := (h K hk hrU c).test hk (he.mono hrU) (fun y hy => he0 y (hrU hy)) hr hf hc hn hfk hq
    (hV.of_isClosed_subset (isClosed_tsupport _) hsub) hq0 hqk (fun y _ => hqf y)
  refine ht'.trans_eq (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_)
  have hv : y ∉ tsupport f := fun h' => hy (hfk (self_subset_cthickening _ h'))
  exact mul_eq_zero_of_left (operator_zero _ hv) _

end
end ZilberPink.Energy.Dirichlet.Weighted

namespace ZilberPink.Energy.Characters

open Function Set Filter MeasureTheory Dirichlet.Weighted
open scoped Topology

theorem sign_of_mesh_comparisons {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}
    (hr : A.Regular e) (hp : ∀ x, 0 < e x)
    (hs : ∀ x, ∃ U ∈ 𝓝 (A.proj x), ∀ K, IsCompact K → K ⊆ U → ∀ c,
      ApproxSteps K (e ∘ (A.chart x).lift) c) : ReciprocalSign A e := by
  apply sign_of_distribution hr hp
  intro x
  obtain ⟨U,hU,hu⟩ := hs x
  obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp hU
  exact ⟨V,ho.mem_nhds hx,distribution_of_steps ho (hr.continuous.comp (A.chart x).cont).continuousOn
    (fun _ _ => (hp _).le) (fun K hk hK c => hu K hk (hK.trans hv) c)⟩

end ZilberPink.Energy.Characters
