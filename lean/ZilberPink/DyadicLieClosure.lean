import ZilberPink.AKSpan
import ZilberPink.ATExponential
import ZilberPink.LocalLieExp

/-!
# From polynomial tangents to density in a connected group

Polynomial tangents push forward under an arbitrary field
embedding. Over the complex numbers, the exponential and
local coordinates propagate Lie containment over the full
connected source group.
-/

namespace ZilberPink.Arithmetic

open Set

theorem Tangent.of_embedding {k K : Type*} [Field k] [Field K] {r : ℕ}
    {S : Set (Square k r)} {A : Square k r} (h : Tangent k S A) (e : k →+* K) :
    Tangent K (e.mapMatrix '' S) (e.mapMatrix A) := by
  letI : Algebra k K := e.toAlgebra
  refine tangent_iff_entries.mpr fun p hp => ?_
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  obtain ⟨q,he,hd⟩ := exists_diffTest_of_linear f p
  have hq : ∀ B ∈ S, MvPolynomial.eval (entries B) q = 0 := by
    intro B hB
    rw [he]
    change f (MvPolynomial.eval (entries (e.mapMatrix B)) p) = 0
    rw [hp _ ⟨B,hB,rfl⟩,map_zero]
  have hh := tangent_iff_entries.mp h q hq
  rw [hd] at hh
  change f (diffTest p (entries (e.mapMatrix 1)) (entries (e.mapMatrix A))) = 0 at hh
  rwa [map_one] at hh

end ZilberPink.Arithmetic

namespace ZilberPink.Coordinates.RationalGroup

open Set Filter NormedSpace Arithmetic MatrixWords
open scoped Topology Matrix.Norms.Frobenius Pointwise

private theorem exp_cancel {r : ℕ} (X : Mat r) : exp X * exp (-X) = 1 := by
  rw [Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp X))

theorem subset_frameClosure_of_tangent {r : ℕ} {G S : Set (Mat r)} (hG : RationalGroup G)
    (hc : IsPreconnected G) (h₁ : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (ht : lieSpace hG ≤ matrixTangent S) : G ⊆ frameClosure S := by
  have hm' (A B : Mat r) (hA : A ∈ affine S) (hB : B ∈ affine S) : A * B ∈ affine S := by
    apply affine_mono _ (mul_mem_affine hA hB)
    rintro _ ⟨X,hX,Y,hY,rfl⟩
    exact hm X hX Y hY
  have he (X : Mat r) (hX : X ∈ lieSpace hG) : exp X ∈ affine S := by
    have h : Tangent ℂ S X := ht hX
    simpa only [one_smul] using (h.exp_mem h₁ hm 1).2
  haveI : PreconnectedSpace G := Subtype.preconnectedSpace hc
  have hl : IsLocallyConstant (fun B : G => B.val ∈ affine S) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun B => ?_
    obtain ⟨D,hD,hBD,hDB⟩ := hG.inverse_mem B.val B.property
    have hu : Tendsto (fun y : G => D * y.val) (𝓝 B) (𝓝 1) := by
      simpa only [hDB] using (show Continuous (fun y : G => D * y.val) by fun_prop).tendsto B
    filter_upwards [hu.eventually (hG.eventually_exp univ_mem)] with y hy
    obtain ⟨X,_,hX⟩ := hy (hG.mul_mem _ hD _ y.property)
    have hB : B.val * exp X.val = y.val := by rw [hX,← mul_assoc,hBD,one_mul]
    have hy' : y.val * exp (-X.val) = B.val := by
      rw [← hB,mul_assoc,exp_cancel,mul_one]
    apply propext
    exact ⟨fun h => hy' ▸ hm' _ _ h (he _ ((lieSpace hG).neg_mem X.property)),
      fun h => hB ▸ hm' _ _ h (he _ X.property)⟩
  intro B hB
  refine ⟨hG.det_ne hB,?_⟩
  exact (hl.apply_eq_of_preconnectedSpace ⟨B,hB⟩ ⟨1,hG.one_mem⟩).mpr (subset_affine _ h₁)

end ZilberPink.Coordinates.RationalGroup
