import ZilberPink.SpinJetMatrix

/-!
# Arithmetic jets of the inverse fundamental matrix
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Motion

variable {r : ℕ} {δ : ArithmeticDerivation} {n : ℕ} {x : ℂ} {F U : ℂ → Mat r}

theorem inv (h : Motion δ n x F U) (hd : (F x).det ≠ 0) :
    Motion δ n x (fun t => (F t)⁻¹) (fun t => -((F t)⁻¹ * U t * (F t)⁻¹)) := by
  let G := fun t => (F t)⁻¹
  obtain ⟨V,hk⟩ := exists_truncation δ n (LogDegree.analytic_inverse h.left hd)
  have hu : ∀ᶠ t in 𝓝 x, IsUnit (F t).det :=
    ((continuous_id.matrix_det.continuousAt.comp h.left.continuousAt).eventually_ne hd).mono
      fun _ ht => isUnit_iff_ne_zero.mpr ht
  have he : Motion δ n x (fun _ => 0) (fun t => U t * G t + F t * V t) := by
    refine ((h.mul hk).sub (fixed 1)).congr ?_ ?_
    · filter_upwards [hu] with t ht
      rw [mul_nonsing_inv _ ht,RationalChange.one_l,sub_self]
    exact .of_forall fun _ => sub_zero _
  refine (hk.sub (hk.mul he)).congr (.of_forall fun _ => by simp) ?_
  filter_upwards [hu] with t ht
  change V t - (V t * 0 + (F t)⁻¹ * (U t * (F t)⁻¹ + F t * V t)) = _
  rw [mul_zero,zero_add,mul_add,←mul_assoc,←mul_assoc,nonsing_inv_mul _ ht,one_mul]
  abel

end Motion
end
end ZilberPink.Fuchsian.SpinSquare
