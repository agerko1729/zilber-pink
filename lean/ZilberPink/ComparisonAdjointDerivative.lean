import ZilberPink.ComparisonTraceLift
import ZilberPink.RationalLieSpace
import ZilberPink.TSTensor
import ZilberPink.MXBlock

/-!
# The differential of a rational group representation

The Lie space of the polynomial closure of the graph is the
graph of the derivative on the source Lie space. Rational
descent there avoids applying a discontinuous automorphism
of the coefficient field to an analytic limit.
-/

namespace ZilberPink.Coordinates.RegularHom

open MatrixWords HodgeSum
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {r s : ℕ} {G : Set (Mat r)} {φ : Mat r → Mat s}

private def blockLinear : Mat r × Mat s →ₗ[ℂ] Mat (r+s) where
  toFun p := block p.1 p.2
  map_add' p q := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  map_smul' c p := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem derivative_map (h : RegularHom G φ) (hG : RationalGroup G) (σ : ℂ ≃+* ℂ)
    {T : Mat r} (hT : T ∈ lie G) : fderiv ℂ φ 1 (T.map σ) = (fderiv ℂ φ 1 T).map σ := by
  let f := fun A => block A (φ A)
  have hf : RegularHom G f := (TensorExpr.standard.regularHom hG).sumMatrix h
  let H := frameClosure (f '' G)
  have hH : RationalGroup H := hf.rational_image_closure hG
  have he := hf.map_lieSpace_of_dominant hG hH
    (fun _ ha => ⟨hf.det_ne hG ha,subset_affine _ ⟨_,ha,rfl⟩⟩) (fun _ ha => ha.2)
  have hd (X : Mat r) : fderiv ℂ f 1 X = block X (fderiv ℂ φ 1 X) := by
    let L := (blockLinear (r:=r) (s:=s)).toContinuousLinearMap
    have hφ : HasFDerivAt φ (fderiv ℂ φ 1) 1 := (h.analyticAt (by simp)).differentiableAt.hasFDerivAt
    have hh := L.hasFDerivAt.comp 1 ((hasFDerivAt_id _).prodMk hφ)
    change HasFDerivAt f _ _ at hh
    rw [hh.fderiv]
    rfl
  have ht : fderiv ℂ f 1 T ∈ lieSpace hH := he ▸ ⟨T,hT,rfl⟩
  have hu : (fderiv ℂ f 1 T).map σ ∈ lieSpace hH := hH.map_mem_lie σ ht
  rw [← he] at hu
  obtain ⟨X,_,hx⟩ := hu
  change fderiv ℂ f 1 X = (fderiv ℂ f 1 T).map σ.toRingHom at hx
  rw [hd,hd,block_map] at hx
  have hx' : X = T.map σ := by simpa only [firstMat_block] using congrArg firstMat hx
  rw [hx'] at hx
  simpa only [secondMat_block] using congrArg secondMat hx

end
end ZilberPink.Coordinates.RegularHom
