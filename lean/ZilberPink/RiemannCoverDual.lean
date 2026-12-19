import ZilberPink.RiemannCoverIsometry
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

private theorem bounded_factor {E V : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (L : E →ₗ[ℂ] V) (M : E →ₗ[ℂ] ℂ)
    {C : ℝ} (hb : ∀ x, ‖M x‖ ≤ C * ‖L x‖) : ∃ S : V →L[ℂ] ℂ, ∀ x, S (L x) = M x := by
  obtain ⟨g,hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have he (y : L.range) : L (g y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hg y)
  have hn (y : L.range) : ‖(M.comp g) y‖ ≤ C * ‖y‖ := by
    change ‖M (g y)‖ ≤ C * ‖y.val‖
    rw [← he y]
    exact hb _
  obtain ⟨S,hs,_⟩ := exists_extension_norm_eq L.range ((M.comp g).mkContinuous C hn)
  refine ⟨S,fun x => (hs (L.rangeRestrict x)).trans ?_⟩
  change M (g (L.rangeRestrict x)) = M x
  have h := hb (g (L.rangeRestrict x) - x)
  rw [map_sub,map_sub,he,show (L.rangeRestrict x).val = L x from rfl,sub_self,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

theorem exists_solution (β : tests A) :
    ∃ S : (Lp ℂ 2 A.area × Lp ℂ 2 A.area) →L[ℂ] ℂ,
      ∀ f : tests A, S (weighted A (diff A plus f)) = pairing β f := by
  obtain ⟨C,hC⟩ := pairing_estimate β
  exact bounded_factor ((weighted A).comp (diff A plus)) (pairing β) hC

theorem norm_lp_le (f : tests A) {K : Set Ω} (hk : IsCompact K) (hs : support f.val ⊆ K)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x ∈ K, ‖f.val x‖ ≤ M) :
    ‖lp A f‖ ≤ M * (1 + A.area.real K) := by
  haveI := A.euclidean_area.locallyFinite
  have he : ‖lp A f‖ ^ 2 = ‖∫ x in K, star (f.val x) * f.val x ∂A.area‖ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hh : f.val x = 0 := not_ne_iff.mp (fun hn => hx (hs hn))
      simp [hh]),← inner_lp,inner_self_eq_norm_sq_to_K]
    simp
  have hi : ‖lp A f‖ ^ 2 ≤ M^2 * A.area.real K := by
    rw [he]
    refine norm_setIntegral_le_of_norm_le_const hk.measure_lt_top fun x hx => ?_
    rw [norm_mul,norm_star,← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2
  have ha : 0 ≤ A.area.real K := measureReal_nonneg
  have hu : A.area.real K ≤ (1 + A.area.real K)^2 := by nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact hi.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg M))

theorem weighted_le (f : tests A) {K : Set Ω} (hk : IsCompact K) (hs : support f.val ⊆ K)
    {M R : ℝ} (hm : 0 ≤ M) (hr : 1 ≤ R) (hb : ∀ x ∈ K, ‖f.val x‖ ≤ M)
    (hz : ∀ x ∈ K, ‖A.proj x‖ ≤ R) :
    ‖weighted A f‖ ≤ R * M * (1 + A.area.real K) := by
  change max ‖lp A f‖ ‖lp A (times (Field.proj A) f)‖ ≤ _
  apply max_le
  · exact norm_lp_le f hk hs (by positivity) (fun x hx => (hb x hx).trans (le_mul_of_one_le_left hm hr))
  refine norm_lp_le _ hk ?_ (by positivity) ?_
  · exact fun _ hh => hs (right_ne_zero_of_mul hh)
  intro x hx
  change ‖A.proj x * f.val x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hz x hx) (hb x hx) (norm_nonneg _) (by positivity)

end
end ZilberPink.RiemannCover
