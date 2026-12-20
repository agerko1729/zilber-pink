import ZilberPink.PermutedSpinJoint

/-! Persistence at a jointly generic point on different punctured planes. -/

namespace ZilberPink.Fuchsian.SpinSquare.Cross

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine HodgeSum
variable {r : ℕ} {P Q : Finset ℂ} {E : Mat r}
    (W : Variation (model P) r) (U : Variation (model Q) r) (hw : W.weight = 0) (hu : U.weight = 0)

def paired : Variation (Plane.M P Q) (r+r) :=
  ((⟨r,W,hw⟩ : WeightedVariation (ThreePointOptima.base P).M 0).externalPair
    (⟨r,U,hu⟩ : WeightedVariation (ThreePointOptima.base Q).M 0)).V

theorem pair_germ {i x : Space P} {k y : Space Q} (hx : x ∈ W.patch i) (hy : y ∈ U.patch k)
    (hmax : (paired W U hw hu).dimPointLie ⟨x,y⟩ = (paired W U hw hu).data.g (whole _))
    (hE : ∀ σ : ℂ ≃+* ℂ, E.map σ = E) (he : WeightZeroMap E W.label (W.H i x) U.label (U.H k y)) :
    (model P).Near x (fun t => t ∈ W.patch i ∧ WeightZeroMap E W.label (W.H i t) U.label (U.H k y)) := by
  let V := paired W U hw hu
  let j : Plane.Pair P Q := ⟨i,k⟩
  let b : Plane.Pair P Q := ⟨x,y⟩
  have hj : b ∈ V.patch j := ⟨hx,hy⟩
  have h₀ : V.weight = 0 := hw
  have op (t : Space P) (ht : t ∈ W.patch i) (z : ℂ) :
      torusOperator 0 V.label (V.H j ⟨t,y⟩) z =
        block (torusOperator 0 W.label (W.H i t) z) (torusOperator 0 U.label (U.H k y) z) :=
    torus_block _ _ _ (W.polarized _ _ ht).basis (U.polarized _ _ hy).basis _
  have hT : WeightZeroMap (homBlock E) V.label (V.H j b) V.label (V.H j b) := by
    intro z hz
    rw [op x hx,homBlock_mul_block,block_mul_homBlock,he z hz]
  have hR (σ : ℂ ≃+* ℂ) : (homBlock E).map σ = homBlock E :=
    (homBlock_map E σ.toRingHom).trans (congrArg homBlock (hE σ))
  obtain ⟨A⟩ := ((ThreePointOptima.base P).product (ThreePointOptima.base Q)).smooth.2.exists_local_plot b
  have hg := V.groupGerm_of_max (Y:=whole _) A hj hmax
  have hd := ((model P).regular_mk_right (model Q) y).preimage_near (y:=x) hg
  refine hd.mono fun t ht => ?_
  obtain ⟨h₁,h₂⟩ := ht (mem_univ _)
  refine ⟨h₁.1,fun z hz => ?_⟩
  have hg' := h₂ (torus_le_pointGroup _ _ _ (torusOperator_mem V.weight V.label _ (V.polarized _ _ h₁).basis hz))
  change torusOperator V.weight V.label (V.H j ⟨t,y⟩) z ∈ pointGroup V.weight V.label (V.H j b) at hg'
  rw [h₀] at hg'
  have hh := (Permuted.commute_point (V.polarized _ _ hj).basis hR hT hg').eq.symm
  rw [op t h₁.1,homBlock_mul_block,block_mul_homBlock] at hh
  exact homMap_injective (r:=r) hh

end
end ZilberPink.Fuchsian.SpinSquare.Cross
