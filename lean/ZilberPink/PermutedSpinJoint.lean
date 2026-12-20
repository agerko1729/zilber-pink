import ZilberPink.PermutedSpinDefs
import ZilberPink.SpinInnerGraph
import ZilberPink.ASBlock
import ZilberPink.MatchingLieCentral

/-!
# Persistence of a rational intertwiner at a jointly generic point

A singular rational matrix can identify two Hodge summands while
annihilating their complements. At a generic point of the product
the intertwining identity must hold with the arguments moving independently.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open MatrixWords
variable {r : ℕ} {E : Mat r}

theorem commute_point {a : Fin r → ℤ} {B : Mat r} (hB : B.det ≠ 0)
    (hE : ∀ σ : ℂ ≃+* ℂ, E.map σ = E) (he : WeightZeroMap E a B a B)
    {T : Mat r} (ht : T ∈ pointGroup 0 a B) : Commute T E := by
  let S := {A : Mat r | Commute A E}
  have hG : RationalGroup (frameClosure S) := by
    apply RegularHom.rational_closure
    · exact Commute.one_left _
    · exact fun _ hA _ hC => (show Commute _ _ from hA).mul_left hC
    intro σ A hA
    have hv := congrArg σ.toRingHom.mapMatrix (show A * E = E * A from hA)
    rw [map_mul,map_mul] at hv
    change A.map σ * E.map σ = E.map σ * A.map σ at hv
    rwa [hE] at hv
  have hu : hodgeTorus 0 a B ⊆ frameClosure S := by
    intro A hA
    refine ⟨torus_invertible 0 a B hB hA,subset_affine _ ?_⟩
    obtain ⟨z,hz,h⟩ := hA
    rw [(torusOperator_iff 0 a B hB z _).mpr h]
    exact (he z hz).symm
  exact Arithmetic.commutes_on_span E (s:=S) (fun _ h => h)
    (affine_mem_span (pointGroup_le _ _ _ hG hu ht).2)

open AffineLine HodgeSum
variable {P : Finset ℂ} (W : Variation (model P) r) (hw : W.weight = 0)

def paired : Variation (Plane.M P P) (r+r) :=
  ((⟨r,W,hw⟩ : WeightedVariation (ThreePointOptima.base P).M 0).externalPair
    (⟨r,W,hw⟩ : WeightedVariation (ThreePointOptima.base P).M 0)).V

theorem pair_germ {i x y : Space P} (hx : x ∈ W.patch i) (hy : y ∈ W.patch i)
    (hmax : (paired W hw).dimPointLie ⟨x,y⟩ = (paired W hw).data.g (whole _))
    (hE : ∀ σ : ℂ ≃+* ℂ, E.map σ = E) (he : WeightZeroMap E W.label (W.H i x) W.label (W.H i y)) :
    (model P).Near x (fun t => t ∈ W.patch i ∧ WeightZeroMap E W.label (W.H i t) W.label (W.H i y)) := by
  let V := paired W hw
  let j : Plane.Pair P P := ⟨i,i⟩
  let b : Plane.Pair P P := ⟨x,y⟩
  have hj : b ∈ V.patch j := ⟨hx,hy⟩
  have h₀ : V.weight = 0 := hw
  have op (t : Space P) (ht : t ∈ W.patch i) (z : ℂ) :
      torusOperator 0 V.label (V.H j ⟨t,y⟩) z =
        block (torusOperator 0 W.label (W.H i t) z) (torusOperator 0 W.label (W.H i y) z) :=
    torus_block _ _ _ (W.polarized _ _ ht).basis (W.polarized _ _ hy).basis _
  have hT : WeightZeroMap (homBlock E) V.label (V.H j b) V.label (V.H j b) := by
    intro z hz
    rw [op x hx,homBlock_mul_block,block_mul_homBlock,he z hz]
  have hR (σ : ℂ ≃+* ℂ) : (homBlock E).map σ = homBlock E :=
    (homBlock_map E σ.toRingHom).trans (congrArg homBlock (hE σ))
  obtain ⟨A⟩ := ((ThreePointOptima.base P).product (ThreePointOptima.base P)).smooth.2.exists_local_plot b
  have hg := V.groupGerm_of_max (Y:=whole _) A hj hmax
  have hd := ((model P).regular_mk_right (model P) y).preimage_near (y:=x) hg
  refine hd.mono fun t ht => ?_
  obtain ⟨h₁,h₂⟩ := ht (mem_univ _)
  refine ⟨h₁.1,fun z hz => ?_⟩
  have hg' := h₂ (torus_le_pointGroup _ _ _ (torusOperator_mem V.weight V.label _ (V.polarized _ _ h₁).basis hz))
  change torusOperator V.weight V.label (V.H j ⟨t,y⟩) z ∈ pointGroup V.weight V.label (V.H j b) at hg'
  rw [h₀] at hg'
  have hh := (commute_point (V.polarized _ _ hj).basis hR hT hg').eq.symm
  rw [op t h₁.1,homBlock_mul_block,block_mul_homBlock] at hh
  exact homMap_injective (r:=r) hh

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
