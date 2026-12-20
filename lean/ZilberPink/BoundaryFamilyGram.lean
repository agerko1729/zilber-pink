import ZilberPink.BoundaryFamilyTransport
import ZilberPink.FlatFormIsotropy

/-! A flat form and its Gram matrix at the marking control isotropy
in every continuation of the initial frame. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Infinitesimal Coordinates DiskFlow
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {D : Set ℂ}
  {A B : ℂ → Mat r} {M N F : Mat r} {x z : ℂ}

theorem Reach.gram (ho : IsOpen D) (ha : AnalyticOnNhd ℂ A D) (hd : M.det ≠ 0)
    (hb : ∀ t ∈ D, Between A (FlatForm.dual A) B t) (h : Reach D A x M z N) :
    N.transpose * B z * N = M.transpose * B x * M := by
  obtain ⟨hx,hz,γ,f,hf,h₀,h₁⟩ := h
  let K := M.transpose * B x * M
  let T : Mat r →L[ℂ] Mat r := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hd' := hf.linear_det ha (h₀.symm ▸ hd)
  have hA : AnalyticOnNhd ℂ (FlatForm.dual A) D := fun t ht => ((T.analyticAt _).comp (ha t ht)).neg
  have hg : Along (Between A (FlatForm.dual A)) γ (fun t => B (γ t).val) := fun t =>
    ⟨B,(ho.eventually_mem (γ t).property).mono hb,Eventually.of_forall fun _ => rfl⟩
  have hk : Along (Between A (FlatForm.dual A)) γ (fun t => FlatForm.transform (f t) K) := by
    intro t
    obtain ⟨V,hV,hv⟩ := hf t
    have hn : (V (γ t).val).det ≠ 0 := hv.self_of_nhds ▸ hd' t
    refine ⟨fun z => FlatForm.transform (V z) K,?_,hv.mono fun _ h => congrArg (fun U => FlatForm.transform U K) h⟩
    filter_upwards [hV,(continuous_id.matrix_det.continuousAt.comp hV.self_of_nhds.continuousAt).eventually_ne hn] with u hu hn
    exact FlatForm.derivative K hu hn
  have he : B (γ 0).val = FlatForm.transform (f 0) K := by
    rw [γ.source,h₀]
    exact FlatForm.transform_unique _ _ _ hd rfl
  have hh := congrFun ((comparisonTable ha hA).eq_of_same hg hk he) 1
  simp only [γ.target,h₁] at hh
  rw [hh,FlatForm.transform_eq _ _ (h₁ ▸ hd' 1)]

theorem isotropic_of_entries (h : ∀ i j, w < a i + a j → (F.transpose * Q.map (algebraMap ℚ ℂ) * F) i j = 0) :
    BoundaryPositivity.Isotropic w a Q F := by
  rintro p _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
  rw [pairing_eq_dotProduct,Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : p ≤ a i
  swap
  · rw [hu i hi,zero_mul]
  apply mul_eq_zero_of_right
  unfold mulVec dotProduct
  apply Finset.sum_eq_zero
  intro j _
  change (F.transpose * Q.map (algebraMap ℚ ℂ) * F) i j * v j = 0
  by_cases hj : w+1-p ≤ a j
  · rw [h i j (by omega),zero_mul]
  rw [hv j hj,mul_zero]

theorem Reach.isotropic (ho : IsOpen D) (ha : AnalyticOnNhd ℂ A D) (hd : M.det ≠ 0)
    (hb : ∀ t ∈ D, Between A (FlatForm.dual A) B t)
    (hg : M.transpose * B x * M = Q.map (algebraMap ℚ ℂ))
    (hf : ∀ i j, w < a i + a j → (F.transpose * B z * F) i j = 0)
    (h : Reach D A x M z N) : BoundaryPositivity.Isotropic w a Q (N⁻¹ * F) := by
  have he := FlatForm.transform_unique N _ _ (h.det ha hd) ((h.gram ho ha hd hb).trans hg)
  rw [he] at hf
  exact isotropic_of_entries (by simpa only [FlatForm.transform,transpose_mul,mul_assoc] using hf)

end
end ZilberPink.Fuchsian.BoundaryFamily
