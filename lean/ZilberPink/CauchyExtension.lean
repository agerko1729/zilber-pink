import ZilberPink.RiemannCoverDual

/-!
# Extension of a dominated functional with the same norm bound
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

theorem bounded_extension {E V : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (L : E →ₗ[ℂ] V) (M : E →ₗ[ℂ] ℂ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖M x‖ ≤ C * ‖L x‖) : ∃ S : V →L[ℂ] ℂ, ‖S‖ ≤ C ∧ ∀ x, S (L x) = M x := by
  obtain ⟨g,hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have he (y : L.range) : L (g y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hg y)
  have hn (y : L.range) : ‖(M.comp g) y‖ ≤ C * ‖y‖ := by
    change ‖M (g y)‖ ≤ C * ‖y.val‖
    rw [← he y]
    exact hb _
  obtain ⟨S,hs,heq⟩ := exists_extension_norm_eq L.range ((M.comp g).mkContinuous C hn)
  have hn' : ‖S‖ ≤ C := by rw [heq];exact ContinuousLinearMap.opNorm_le_bound _ hc hn
  refine ⟨S,hn',fun x => (hs (L.rangeRestrict x)).trans ?_⟩
  change M (g (L.rangeRestrict x)) = M x
  have h := hb (g (L.rangeRestrict x) - x)
  rw [map_sub,map_sub,he,show (L.rangeRestrict x).val = L x from rfl,sub_self,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
end
end ZilberPink.RiemannCover
