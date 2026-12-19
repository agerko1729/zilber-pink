import ZilberPink.RestrictedCharacters
import ZilberPink.SpreadExtension
import ZilberPink.AAGCurveBasepoint

/-!
# A necessary orbit condition for any total representation

Each translate of a subrepresentation of the restricted
representation embeds in that same restriction.
-/

namespace ZilberPink

open Function Set Arithmetic

theorem Arithmetic.finite_orbit_of_total {G N : Type} [Group G] [Group N]
    (i : N →* G) (α : G → MulAut N) (ha : ∀ g n, i (α g n) = g * i n * g⁻¹)
    {r s : ℕ} (ρ : G →* Square ℂ r) (σ : N →* Square ℂ s)
    (X : Matrix (Fin r) (Fin s) ℂ) (hi : Injective X.mulVec)
    (he : ∀ n, ρ (i n) * X = X * σ n) : (traceOrbit α (matrixTrace σ)).Finite := by
  let J : G → Matrix (Fin r) (Fin s) ℂ := fun g => ρ g⁻¹ * X
  have hJ (g : G) : Injective (J g).mulVec := by
    have hh : ρ g * J g = X := by
      rw [show J g = ρ g⁻¹ * X from rfl,← Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.one_mul]
    intro x y h
    apply hi
    simpa only [Matrix.mulVec_mulVec,hh] using congrArg (ρ g).mulVec h
  refine finite_restricted_characters (fun n => ρ (i n)) (fun g n => σ (α g n)) J hJ ?_
  intro g n
  have h : i n * g⁻¹ = g⁻¹ * i (α g n) := by rw [ha,← mul_assoc,inv_mul_cancel_left]
  change ρ (i n) * (ρ g⁻¹ * X) = (ρ g⁻¹ * X) * σ (α g n)
  rw [← Matrix.mul_assoc,← map_mul,h,map_mul,Matrix.mul_assoc,he,Matrix.mul_assoc]

namespace Coordinates.FaithfulSpread

variable {A : ModelObj} {z : A.X} (D : FaithfulSpread A z) {r s : ℕ} (V : Variation A.M r)

theorem finite_of_total (ρ : D.total →* Square ℂ s) (X : Matrix (Fin s) (Fin r) ℂ)
    (hi : Injective X.mulVec) (he : ∀ n, ρ (D.toPointedSpread.fiberLoops n) * X = X * V.piMatrices (A.M.point z) n) :
    D.FiniteTraceOrbit V :=
  (D.finite_iff_complex V).mpr (finite_orbit_of_total _ _ D.splitExact.conjugation_val ρ _ X hi he)

theorem finite_of_inclusion (W : Variation D.S.M s) (X : Matrix (Fin s) (Fin r) ℂ)
    (hi : Injective X.mulVec)
    (he : ∀ n, (W.pullback D.regular_i).piMatrices (A.M.point z) n * X = X * V.piMatrices (A.M.point z) n) :
    D.FiniteTraceOrbit V := by
  rw [W.piMatrices_pullback] at he
  exact D.finite_of_total V (W.piMatrices _) X hi he

end Coordinates.FaithfulSpread
end ZilberPink
