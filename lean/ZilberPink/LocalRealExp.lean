import ZilberPink.LocalLieExp

namespace ZilberPink.Coordinates.RationalGroup

open Filter NormedSpace
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)

private theorem eventually_real_of_exp :
    ∀ᶠ X in 𝓝 (0 : Mat r), (exp X).map (starRingEnd ℂ) = exp X → X.map (starRingEnd ℂ) = X := by
  let I := ContinuousLinearEquiv.refl ℂ (Mat r)
  have hd : HasStrictFDerivAt exp I.toContinuousLinearMap 0 := hasStrictFDerivAt_exp_zero
  let c := fun X : Mat r => X.map (starRingEnd ℂ)
  have hc : Continuous c :=
    continuous_pi fun i => continuous_pi fun j =>
      Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply i))
  have h₀ : c 0 = 0 := Matrix.map_zero _ (map_zero _)
  have ht : Tendsto c (𝓝 0) (𝓝 0) := by simpa only [h₀] using hc.tendsto 0
  filter_upwards [hd.eventually_left_inverse, ht.eventually hd.eventually_left_inverse] with X hx hy he
  have h : exp (c X) = exp X := by
    change exp X.conjTranspose.transpose = exp X
    rw [Matrix.exp_transpose, Matrix.exp_conjTranspose]
    exact he
  exact hy.symm.trans ((congrArg (hd.localInverse exp I 0) h).trans hx)

include hG in
/-- All sufficiently small real group elements are joined to the
identity inside the real group by an exponential path. -/
theorem eventually_mem_realIdentityGroup :
    ∀ᶠ T in 𝓝 (1 : Mat r), T ∈ G → T.map (starRingEnd ℂ) = T → T ∈ realIdentityGroup G := by
  obtain ⟨L, ha, h₀, he⟩ := hG.exists_local_exp
  have ht : Tendsto (fun T => (L T).val) (𝓝 1) (𝓝 0) :=
    (continuous_subtype_val.tendsto (0 : lieSpace hG)).comp (h₀ ▸ ha.continuousAt.tendsto)
  filter_upwards [he, ht.eventually eventually_real_of_exp] with T he hr hm hc
  have hx := he hm
  have hR : (L T).val ∈ realLieSpace hG := ⟨(L T).property, hr (by rwa [hx])⟩
  exact hx ▸ hG.exp_mem_realIdentityGroup hR

end ZilberPink.Coordinates.RationalGroup
