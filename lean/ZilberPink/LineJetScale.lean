import ZilberPink.LineJetTensors

/-! A common projective move of the two tensors rescales to an exact
isomorphism of the original bilinear operations. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Coordinates Matrix
open scoped Matrix
noncomputable section

variable {r : ℕ} {x y : ℂ} {A B : Data r} {M Q R : Mat r}

theorem exists_bracket_scale (hM : M.det ≠ 0) (hQ : Q.det ≠ 0)
    (hc : OrbitDescent.LineMoves (formTensor Q) (formTensor R) M)
    (hd : OrbitDescent.LineMoves (operationTensor A x Q) (operationTensor B y R) M) :
    ∃ t : ℂ, t ≠ 0 ∧ BracketMap (t • M) (bracket A x) (bracket B y) := by
  obtain ⟨c,hc,he⟩ := hc
  obtain ⟨d,hd,hf⟩ := hd
  let L := Q*Mᵀ
  have hL : L.det ≠ 0 := by rw [show L = Q*Mᵀ from rfl,det_mul,det_transpose]; exact mul_ne_zero hQ hM
  have h₁ (j) : M.mulVec (L.col j) = c • R.col j := by
    funext i
    have e := congrFun (congrFun he ()) ![i,j]
    rw [form_action] at e
    exact e
  have h₂ (j k) : M.mulVec (bracket A x (L.col j) (L.col k)) = d • bracket B y (R.col j) (R.col k) := by
    funext i
    have e := congrFun (congrFun hf ()) ![i,j,k]
    rw [operation_action] at e
    exact e
  let t := d / c^2
  have et : t*d = (t*c)*(t*c) := by unfold t;field_simp
  refine ⟨t,div_ne_zero hd (pow_ne_zero _ hc),bracketMap_of_cols hL fun j k => ?_⟩
  simp only [smul_mulVec,h₁,h₂,smul_smul,bracket_smul,et]

end
end ZilberPink.Fuchsian.FilteredLine.LineJet
