import ZilberPink.DirichletIterationSign
import ZilberPink.DirichletIterationMotion
import ZilberPink.DirichletWeightedSign

/-!
# The weak reciprocal inequality for the whole-energy infimum

The surface is a finitely punctured plane. The representation is
fixed on the covering as the punctures move. Neither existence nor
smooth dependence of harmonic representatives is assumed.
-/

/-!
## The weak reciprocal inequality on an arbitrary open planar set
-/

namespace ZilberPink.Energy.Dirichlet.Weighted.Distribution

open Set Filter Function MeasureTheory
open scoped Topology ContDiff

variable {e : ℂ → ℝ} {U : Set ℂ}

theorem of_scaled {a : ℝ} (ha : 0 < a) (h : Distribution U (fun t => a * e t)) : Distribution U e := by
  intro c f hf hc ht hn
  have he := h c f hf hc ht hn
  have hv (x : ℂ) : operator (-c) f x * (a*e x) = a*(operator (-c) f x * e x) := by ring
  simp_rw [hv] at he
  rw [integral_const_mul] at he
  exact nonneg_of_mul_nonneg_right he ha

theorem reciprocal_sign (h : Distribution U e) (ho : IsOpen U) (hl : LocallyLipschitzOn U e)
    (hp : ∀ t ∈ U, 0 < e t) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ U) (hn : ∀ t, 0 ≤ f t) :
    (∫ t, fderiv ℝ f t (gradient (Weak.reciprocal ∘ e) t)) ≤ 0 := by
  classical
  let g := U.piecewise e (fun _ => 0)
  have hg : Measurable g := hl.continuousOn.measurable_piecewise continuousOn_const ho.measurableSet
  have he : EqOn e g U := fun _ hx => (piecewise_eq_of_mem _ _ _ hx).symm
  have hG : LocallyLipschitzOn U g := by
    intro x hx
    obtain ⟨L,V,hV,hf'⟩ := hl hx
    refine ⟨L,V ∩ U,inter_mem hV self_mem_nhdsWithin,fun t ht' s hs' => ?_⟩
    rw [← he ht'.2,← he hs'.2]
    exact hf' ht'.1 hs'.1
  have hL := h.mono Subset.rfl he
  have hv := sign_of_local_laplacian (fun x hx => hL.local_laplacian hG hg
    (fun t ht' => (he ht') ▸ hp t ht') (ho.mem_nhds hx)) hf hc ht hn
  refine le_trans (integral_congr_ae (.of_forall fun t => ?_)).le hv
  by_cases hy : t ∈ tsupport f
  · have hh : Weak.reciprocal ∘ e =ᶠ[𝓝 t] Weak.reciprocal ∘ g :=
      (ho.eventually_mem (ht hy)).mono fun _ hx => congrArg _ (he hx)
    change fderiv ℝ f t (gradient (Weak.reciprocal ∘ e) t) = fderiv ℝ f t (gradient (Weak.reciprocal ∘ g) t)
    rw [gradient,gradient,hh.fderiv_eq]
  simp only [fderiv_of_notMem_tsupport ℝ hy,ContinuousLinearMap.zero_apply]

end ZilberPink.Energy.Dirichlet.Weighted.Distribution

/-! ## Passing to the infimum -/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Filter Set Function Cut Hermitian MeasureTheory Weighted
open scoped Topology ContDiff
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U : Set ℂ} (B : Deformation U)
    {P : Finset ℂ} (hp : X.base = (P : Set ℂ)ᶜ) (ho : IsOpen U) (hi : (wholeValues X ρ).Nonempty)

include hp ho hi in
theorem wholeEnergy_distribution : Distribution U (fun t => wholeEnergy (B.covers X t) ρ) := by
  obtain ⟨z,hz⟩ := P.finite_toSet.exists_notMem
  obtain ⟨p,_⟩ := X.onto ⟨z,by rw [hp]; exact hz⟩
  letI : Nonempty Ω := ⟨p⟩
  have hl := B.wholeEnergy_locallyLipschitz ho hi
  obtain ⟨_,L,hL,_⟩ := hi
  refine Distribution.of_scaled (show (0:ℝ) < 16 by norm_num) ?_
  exact B.variation_distribution hp hL ho (continuousOn_const.mul hl.continuousOn) (fun _ _ => rfl)

include hp ho hi in
theorem wholeEnergy_reciprocal_sign (hpos : 0 < wholeEnergy X ρ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ U) (hn : ∀ t, 0 ≤ f t) :
    (∫ t, fderiv ℝ f t (gradient (fun s => -1 / wholeEnergy (B.covers X s) ρ) t)) ≤ 0 := by
  refine (B.wholeEnergy_distribution hp ho hi).reciprocal_sign ho
    (B.wholeEnergy_locallyLipschitz ho hi) ?_ hf hc ht hn
  intro t _
  exact ((B.marking X t).log_compare (by norm_num) (B.forward_two t) hi hpos).1

end
end ZilberPink.Energy.Dirichlet.Deformation
