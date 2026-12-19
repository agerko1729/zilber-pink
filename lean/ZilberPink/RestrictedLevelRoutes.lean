import ZilberPink.LoopProjectionConclusion

/-! A smooth dominant pullback with principal monodromy at every reference point. -/

namespace ZilberPink.Coordinates.Variation

open Function Set PrincipalLevel
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

theorem exists_principal_dominant (hs : M.Smooth) (l : ℕ) [NeZero l] :
    ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
      DenseRange f ∧ ∀ t e, e ∈ (V.pullback hf).monodromyGroup t → e.Principal l := by
  let z := Classical.arbitrary X
  let K := integralKernel (V.integerPiMatrices z) l
  letI : K.Normal := by unfold K integralKernel; infer_instance
  obtain ⟨B,f,hf,hd,hk⟩ := M.exists_dominant_kernel hs z K
    (ne_of_gt (index_integralKernel (V.integerPiMatrices z) l).1)
  refine ⟨B,f,hf,hd,?_⟩
  rintro x e ⟨γ,rfl⟩
  letI := M.pathConnected_points
  let δ := PathConnectedSpace.somePath (M.point z) (M.point (f x))
  let β := (δ.trans (hf.onPath γ)).trans δ.symm
  let a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)
  have hl := (mem_integralKernel (V.integerPiMatrices z) l a).mp (hk x γ δ)
  have hp : (V.transportChange β).Principal l := ⟨_,V.integerPiMatrices_cast z a,hl⟩
  have hp' := hp.conjugate (V.transportChange_integral δ)
  unfold β at hp'
  rw [transportChange_trans_mul,transportChange_trans_mul,transportChange_symm] at hp'
  simpa [mul_assoc,pullback_transportChange] using hp'
end
end ZilberPink.Coordinates.Variation
