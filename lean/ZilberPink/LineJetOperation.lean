import ZilberPink.GaugeLineMoving
import ZilberPink.LieDescentUnique

/-! Bilinear operations can be compared on the columns of any invertible matrix. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Coordinates Matrix
noncomputable section

variable {r : ℕ} {x y : ℂ} {A B : Data r}

def bilinear (A : Data r) (x : ℂ) : Vec r →ₗ[ℂ] Vec r →ₗ[ℂ] Vec r where
  toFun u := ∑ i, u i • (A (some i) x).mulVecLin
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c u := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem bilinear_apply (u v : Vec r) : bilinear A x u v = bracket A x u v := by
  change (∑ i, u i • (A (some i) x).mulVecLin) v = _
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,bracket]
  rfl

theorem bracket_smul (c d : ℂ) (u v : Vec r) :
    bracket A x (c • u) (d • v) = (c*d) • bracket A x u v := by
  rw [← bilinear_apply,← bilinear_apply,map_smul (bilinear A x),LinearMap.smul_apply,map_smul,smul_smul]

theorem bracket_sum (u v : Fin r → Vec r) (s t : Vec r) :
    bracket A x (∑ i, s i • u i) (∑ j, t j • v j) =
      ∑ i, ∑ j, (s i*t j) • bracket A x (u i) (v j) := by
  rw [← bilinear_apply,map_sum (bilinear A x),LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,map_sum,smul_smul,bilinear_apply,mul_comm]

theorem columns (M : Mat r) (u : Vec r) : M.mulVec u = ∑ i, u i • M.col i := by
  funext j
  simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col_apply,mul_comm]

theorem bracketMap_of_cols {M Q : Mat r} (hQ : Q.det ≠ 0)
    (h : ∀ i j, M.mulVec (bracket A x (Q.col i) (Q.col j)) =
      bracket B y (M.mulVec (Q.col i)) (M.mulVec (Q.col j))) :
    BracketMap M (bracket A x) (bracket B y) := by
  have hc : Function.Surjective Q.mulVec := fun v =>
    ⟨Q⁻¹.mulVec v,by rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ),one_mulVec]⟩
  intro u v
  obtain ⟨z,rfl⟩ := hc u
  obtain ⟨w,rfl⟩ := hc v
  rw [columns Q z,columns Q w]
  simp only [mulVec_sum,mulVec_smul,bracket_sum,h]

end
end ZilberPink.Fuchsian.FilteredLine.LineJet
