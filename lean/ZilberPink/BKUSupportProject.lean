import ZilberPink.BKUSupportRank

/-!
# A commuting flat projector in an adapted frame

The projector and its derivative preserve the standard filtration.
Consequently both off-diagonal parts of the connection preserve it too.
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates AffineLine Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace CurveSymmetry

variable {r : ℕ} {E X Y : Mat r} {a : Fin r → ℤ} {C : ℂ → Mat r}

theorem supported_left (he : E*E = E) (X : Mat r) : E*(E*X*E) = E*X*E := by
  rw [← mul_assoc,← mul_assoc,he]

theorem supported_right (he : E*E = E) (X : Mat r) : (E*X*E)*E = E*X*E := by
  rw [mul_assoc,he]

theorem supported_commutator (he : E*E = E) (hc : Commute E X) (S : Mat r) :
    (E*X*E)*(E*S*E) - (E*S*E)*(E*X*E) = X*(E*S*E) - (E*S*E)*X := by
  have h₁ : E*X*E = X*E := by rw [hc.eq,mul_assoc,he]
  have h₂ := h₁.trans hc.eq.symm
  have h₃ : (E*X*E)*(E*S*E) = X*(E*S*E) := by rw [h₁,mul_assoc,supported_left he]
  have h₄ : (E*S*E)*(E*X*E) = (E*S*E)*X := by rw [h₂,← mul_assoc,supported_right he]
  rw [h₃,h₄]

/-- Use a coefficient which yields the exact commutator derivative
on the supported matrices. -/
def adjusted (E X : Mat r) := X - (1-E)*X*(1-E)

theorem adjusted_bracket (he : E*E = E) (X Y : Mat r) :
    adjusted E X * (E*Y*E) - (E*Y*E) * adjusted E X = X*(E*Y*E) - (E*Y*E)*X := by
  let Z := E*Y*E
  have hl : (1-E)*Z = 0 := by rw [sub_mul,one_mul,show E * Z = Z from supported_left he Y,sub_self]
  have hr : Z*(1-E) = 0 := by rw [mul_sub,mul_one,show Z * E = Z from supported_right he Y,sub_self]
  have h₁ : (1-E)*X*(1-E)*Z = 0 := by rw [mul_assoc,hl,mul_zero]
  have h₂ : Z*((1-E)*X*(1-E)) = 0 := by rw [← mul_assoc,← mul_assoc,hr,zero_mul,zero_mul]
  change adjusted E X * Z - Z * adjusted E X = X*Z - Z*X
  rw [adjusted,sub_mul,mul_sub Z,h₁,h₂,sub_zero,sub_zero]

theorem adjusted_sub_mem (he : E*E = E) (hp : E ∈ parabolicSpace a 1)
    (h : X*E - E*X ∈ parabolicSpace a 1) : adjusted E X - E*X*E ∈ parabolicSpace a 1 := by
  have hh : adjusted E X - E*X*E = (X*E-E*X)*E - E*(X*E-E*X) := by
    have hx : E * (E * X) = E * X := by rw [← mul_assoc,he]
    unfold adjusted
    simp only [sub_mul,mul_sub,one_mul,mul_one,mul_assoc,he,hx]
    abel
  rw [hh]
  exact (parabolicSpace a 1).sub_mem (parabolic_mul h hp) (parabolic_mul hp h)

theorem parabolic_derivative {z : ℂ} (hd : HasDerivAt C X z) (h : ∀ᶠ t in 𝓝 z, C t ∈ parabolicSpace a 1) :
    X ∈ parabolicSpace a 1 := by
  let L := LinearMap.toContinuousLinearMap (lowerCoordinates a 1)
  have hz : (L ∘ C) =ᶠ[𝓝 z] fun _ => 0 := h.mono fun _ ht => (lowerCoordinates_eq_zero_iff a 1 _ (by simp)).mpr ht
  apply (lowerCoordinates_eq_zero_iff a 1 X (by simp)).mp
  exact (L.hasFDerivAt.comp_hasDerivAt z hd).unique ((hasDerivAt_const z 0).congr_of_eventuallyEq hz)

theorem conjugation_mul {B : Mat r} (hb : B.det ≠ 0) (X Y : Mat r) :
    B*(X*Y)*B⁻¹ = (B*X*B⁻¹)*(B*Y*B⁻¹) := by
  simp only [mul_assoc,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hb)]

end CurveSymmetry

end
end ZilberPink.Fuchsian
