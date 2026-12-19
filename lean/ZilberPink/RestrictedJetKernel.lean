import ZilberPink.RestrictedJetWeight
import ZilberPink.ACUInverse

/-!
# Jets on a locus cut out by analytic equations

Parameters on the kernel of the differential suffice for
recovering the level set locally. There is no smoothness
requirement on the level set.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {x : E}

theorem exists_kernel_parameters (hf : AnalyticAt ℂ f x) :
    let m := finrank ℂ (fderiv ℂ f x).toLinearMap.ker
    ∃ (K : E → Vec m) (R : Vec m → E), AnalyticAt ℂ K x ∧ K x = 0 ∧ AnalyticAt ℂ R 0 ∧
      R 0 = x ∧ ∀ᶠ y in 𝓝 x, f y = f x → R (K y) = y := by
  letI := FiniteDimensional.complete ℂ E
  let S := (fderiv ℂ f x).toLinearMap.ker
  let e := (finBasis ℂ S).equivFun
  let L := LinearMap.toContinuousLinearMap (e.toLinearMap.comp S.subtype.leftInverse)
  let K := fun y => L y - L x
  let J := fun y => (K y,f y)
  let T := L.prod (fderiv ℂ f x)
  have hK : AnalyticAt ℂ K x := (L.analyticAt _).sub analyticAt_const
  have h₀ : K x = 0 := sub_self _
  have hJ : AnalyticAt ℂ J x := hK.prod hf
  have hT : HasStrictFDerivAt J T x := (L.hasStrictFDerivAt.sub_const _).prodMk hf.hasStrictFDerivAt
  have hi : T.toLinearMap.ker = ⊥ := by
    apply le_bot_iff.mp
    intro u hu
    change (L u,fderiv ℂ f x u) = (0,0) at hu
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hu
    change e (S.subtype.leftInverse u) = 0 at h₁
    have he : S.subtype.leftInverse u = ⟨u,h₂⟩ :=
      LinearMap.leftInverse_apply_of_inj S.ker_subtype ⟨u,h₂⟩
    rw [he,e.map_eq_zero_iff] at h₁
    exact congrArg Subtype.val h₁
  let A := LinearMap.toContinuousLinearMap T.toLinearMap.leftInverse
  let I := ContinuousLinearEquiv.refl ℂ E
  have hA : A.comp T = I.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => LinearMap.leftInverse_apply_of_inj hi v
  have hd : HasStrictFDerivAt (A ∘ J) I.toContinuousLinearMap x := by
    rw [← hA]
    exact A.hasStrictFDerivAt.comp x hT
  let B := hd.localInverse (A ∘ J) I x
  have hB : AnalyticAt ℂ B (A (J x)) :=
    (hd.toOpenPartialHomeomorph (A ∘ J)).analyticAt_symm' hd.mem_toOpenPartialHomeomorph_source
      ((A.analyticAt _).comp hJ) hd.hasFDerivAt.fderiv
  let R := fun t => B (A (t,f x))
  have hR : AnalyticAt ℂ R 0 := by
    change AnalyticAt ℂ B (A (K x,f x)) at hB
    rw [h₀] at hB
    exact (hB.comp (A.analyticAt _)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hr : ∀ᶠ y in 𝓝 x, f y = f x → R (K y) = y := by
    filter_upwards [hd.eventually_left_inverse] with y hy he
    change B (A (K y,f y)) = y at hy
    rw [he] at hy
    exact hy
  exact ⟨K,R,hK,h₀,hR,h₀ ▸ hr.self_of_nhds rfl,hr⟩

theorem restrictedParameters_of_equations {r k : ℕ} {G : Set (Mat r)} {φ : Vec k → Mat r}
    {p : Vec k → E} {q : E → Mat r} (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = x) (hq : AnalyticAt ℂ q x)
    (hf : AnalyticAt ℂ f x)
    (he : ∀ᶠ t in 𝓝 0, (φ t)⁻¹ * φ 0 ∈ G → (φ t)⁻¹ * φ 0 = q (p t) ∧ f (p t) = f x) :
    RestrictedParameters G φ (finrank ℂ (fderiv ℂ f x).toLinearMap.ker) := by
  obtain ⟨K,R,hK,hK₀,hR,hR₀,hr⟩ := exists_kernel_parameters hf
  refine ⟨K ∘ p,q ∘ R,(hK.comp_of_eq hp h₀).differentiableAt,by simp [h₀,hK₀],hq.comp_of_eq hR hR₀,?_⟩
  filter_upwards [he,(h₀ ▸ hp.continuousAt.tendsto).eventually hr] with t he hr hm
  obtain ⟨h,h'⟩ := he hm
  exact h.trans (congrArg q (hr h').symm)

end
end ZilberPink.Coordinates.Jets
