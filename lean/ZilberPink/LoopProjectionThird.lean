import ZilberPink.LoopProjectionKernel

/-!
# A dominant parametrization with torsion-free pullback monodromy
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open Path.Homotopic.Quotient PrincipalLevel

theorem exists_free_of_affine (h : AffineLoopRealization) (hs : M.Smooth) (V : Variation M r) :
    ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
      DenseRange f ∧ ∀ t e, e ∈ (V.pullback hf).monodromyGroup t → IsOfFinOrder e → e = 1 := by
  let z := Classical.arbitrary X
  letI := V.thirdKernel_normal z
  obtain ⟨B,f,hf,hd,hk⟩ := h.kernel hs (V.thirdKernel z) (ne_of_gt (V.thirdKernel_index z).1)
  refine ⟨B,f,hf,hd,?_⟩
  rintro x e ⟨γ,rfl⟩ hγ
  letI := M.pathConnected_points
  let δ := PathConnectedSpace.somePath (M.point z) (M.point (f x))
  let β := (δ.trans (hf.onPath γ)).trans δ.symm
  let a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)
  have hl := (mem_integralKernel (V.integerPiMatrices z) 3 a).mp (hk x γ δ)
  have hp : (V.transportChange β).Principal 3 := ⟨_,V.integerPiMatrices_cast z a,hl⟩
  let E := MulAut.conj (V.transportChange δ)⁻¹
  have he : V.transportChange β = E ((V.pullback hf).transportChange γ) := by
    change V.transportChange β = (V.transportChange δ)⁻¹ *
      (V.pullback hf).transportChange γ * ((V.transportChange δ)⁻¹)⁻¹
    rw [pullback_transportChange,inv_inv,mul_assoc]
    unfold β
    rw [transportChange_trans_mul,transportChange_trans_mul,transportChange_symm]
  rw [he] at hp
  have hi : Injective E.toMonoidHom := E.injective
  exact E.injective ((hp.eq_one (.inl rfl) (hi.isOfFinOrder_iff.mpr hγ)).trans (map_one E).symm)
end
end ZilberPink.Coordinates.Variation
