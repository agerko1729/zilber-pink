import ZilberPink.PolarizedInfinitesimal
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Matrix.Normed

/-!
# Local equations containing the polarized flags in low rank

Use unipotent lowering coordinates based at a polarized splitting.
Take the prescribed entries of the frame and the isotropy
equations for its columns. Their joint differential at the
identity has kernel of dimension at most one in rank at most
three.
-/

namespace ZilberPink.Coordinates.LowerGauge

open Module
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {C : Mat r}

private noncomputable def bilinear (P : Mat r) : Mat r →L[ℂ] Mat r →L[ℂ] Mat r := by
  let f : Mat r →ₗ[ℂ] Mat r →ₗ[ℂ] Mat r :=
    LinearMap.mk₂ ℂ (fun S T : Mat r => S.transpose * P * T)
      (by intros; simp [add_mul]) (by intros; simp)
      (by intros; simp [mul_add]) (by intros; simp)
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp f)

private theorem bilinear_apply (P S T : Mat r) : bilinear P S T = S.transpose * P * T := rfl

private theorem derivative_tests {m : ℕ} (L : (Mat r × Mat r) →L[ℂ] Vec m)
    (B : Mat r →L[ℂ] Mat r →L[ℂ] Mat r) (U : Mat r) :
    fderiv ℂ (fun S => L (S - 1, B S S)) 1 U = L (U, B 1 U + B U 1) := by
  have hi := hasFDerivAt_id (𝕜 := ℂ) (1 : Mat r)
  have hf := (hi.sub_const 1).prodMk (B.hasFDerivAt_of_bilinear hi hi)
  have hh := (L.hasFDerivAt.comp (1 : Mat r) hf).fderiv
  exact DFunLike.congr_fun hh U

private theorem exists_tests (w : ℤ) (a : Fin r → ℤ) :
    ∃ (m : ℕ) (L : (Mat r × Mat r) →L[ℂ] Vec m), ∀ S T, L (S, T) = 0 ↔
      (∀ i j, a j ≤ a i → S i j = 0) ∧ (∀ i j, w < a i + a j → T i j = 0) := by
  let I := {ij : Fin r × Fin r // a ij.2 ≤ a ij.1}
  let J := {ij : Fin r × Fin r // w < a ij.1 + a ij.2}
  let E := (I → ℂ) × (J → ℂ)
  let A : (Mat r × Mat r) →ₗ[ℂ] E :=
    { toFun := fun u => (fun i => u.1 i.val.1 i.val.2, fun j => u.2 j.val.1 j.val.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let e := (finBasis ℂ E).equivFun
  refine ⟨finrank ℂ E, LinearMap.toContinuousLinearMap (e.toLinearMap.comp A), fun S T => ?_⟩
  change e (A (S, T)) = 0 ↔ _
  rw [e.map_eq_zero_iff]
  constructor
  · intro h
    exact ⟨fun i j hij => congrFun (congrArg Prod.fst h) ⟨(i, j), hij⟩,
      fun i j hij => congrFun (congrArg Prod.snd h) ⟨(i, j), hij⟩⟩
  · rintro ⟨hS, hT⟩
    exact Prod.ext (funext fun i => hS _ _ i.property) (funext fun j => hT _ _ j.property)

private theorem analytic_tests {m : ℕ} (L : (Mat r × Mat r) →L[ℂ] Vec m)
    (B : Mat r →L[ℂ] Mat r →L[ℂ] Mat r) :
    AnalyticAt ℂ (fun S => L (S - 1, B S S)) 1 := by
  have hi : AnalyticAt ℂ (fun S : Mat r => S) 1 := analyticAt_id
  have hB : AnalyticAt ℂ (fun S : Mat r => B S S) 1 :=
    (B.analyticAt_bilinear _).comp (hi.prod hi)
  have ha : AnalyticAt ℂ (fun S : Mat r => (S - 1, B S S)) 1 := (hi.sub analyticAt_const).prod hB
  exact (L.analyticAt _).comp ha

private theorem derivative_gram {m : ℕ} (L : (Mat r × Mat r) →L[ℂ] Vec m) (P U : Mat r) :
    fderiv ℂ (fun S => L (S - 1, bilinear P S S)) 1 U = L (U, P * U + U.transpose * P) := by
  rw [derivative_tests, bilinear_apply, bilinear_apply, Matrix.transpose_one, one_mul, mul_one]

private theorem kernel_bound {m : ℕ} (hC : Polarized w a Q C) (hr : r ≤ 3)
    (L : (Mat r × Mat r) →L[ℂ] Vec m) (g : Mat r → Vec m)
    (hL : ∀ S T, L (S, T) = 0 ↔
      (∀ i j, a j ≤ a i → S i j = 0) ∧ (∀ i j, w < a i + a j → T i j = 0))
    (hd : ∀ U, fderiv ℂ g 1 U = L (U, gram Q C * U + U.transpose * gram Q C)) :
    finrank ℂ (fderiv ℂ g 1).ker ≤ 1 := by
  have hk (U : Mat r) (hU : U ∈ (fderiv ℂ g 1).ker) := (hL _ _).mp ((hd U).symm.trans hU)
  exact finrank_lower_tangent_le_one hC hr _ (fun U h => (hk U h).1) (fun U h => (hk U h).2)

/-- These equations are necessary for a polarized filtration in
lowering coordinates. No converse is assumed. -/
theorem exists_flag_equations (hC : Polarized w a Q C) (hr : r ≤ 3) :
    ∃ (m : ℕ) (g : Mat r → Vec m), AnalyticAt ℂ g 1 ∧ finrank ℂ (fderiv ℂ g 1).ker ≤ 1 ∧
      ∀ S, (∀ j k, a k ≤ a j → S j k = (1 : Mat r) j k) →
        C * S ∈ polarizedFrames w a Q → g S = 0 := by
  obtain ⟨m, L, hL⟩ := exists_tests w a
  let P := gram Q C
  let g := fun S => L (S - 1, bilinear P S S)
  refine ⟨m, g, analytic_tests L (bilinear P),
    kernel_bound hC hr L g hL (derivative_gram L P), fun S hs h => ?_⟩
  apply (hL (S - 1) (bilinear P S S)).mpr
  refine ⟨fun i j hij => sub_eq_zero.mpr (hs i j hij), fun i j hij => ?_⟩
  change (bilinear (gram Q C) S S) i j = 0
  rw [bilinear_apply, ← gram_mul]
  exact gram_zero_high h hij

end ZilberPink.Coordinates.LowerGauge
