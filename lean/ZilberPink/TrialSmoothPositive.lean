import ZilberPink.TrialSmoothSupport
import ZilberPink.DirichletAdjoint

/-!
# Averaging preserves a positive definite Hermitian form
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}

variable {n : ℕ} {x : ℂ}

private theorem positive {f : ℂ → ℝ} (hf : ∀ y ∈ closedBall x (radius n), ContinuousAt f y)
    (hp : ∀ y ∈ ball x (radius n), 0 < f y) : 0 < avg f n x := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℂ)) (continuous_weighted hf) (integrable_weighted hf)
  · intro w
    by_cases h : weight n w = 0
    · simp [h]
    exact mul_nonneg ((φ n).nonneg_normed _) (hp _ (inside h)).le
  have h : weight n 0 ≠ 0 := by
    change 0 ∈ Function.support ((φ n).normed volume)
    rw [(φ n).support_normed_eq]
    exact mem_ball_self (radius_pos n)
  exact mul_ne_zero h (hp _ (inside h)).ne'

private def adj : Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Aᴴ
      map_add' := conjTranspose_add
      map_smul' := by intros; simp }

private def pairing (v : Fin r → ℂ) : Mat r →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => star v ⬝ᵥ A.mulVec v
      map_add' := by intros; rw [add_mulVec,dotProduct_add]
      map_smul' := by intros; simp [smul_mulVec,dotProduct_smul] }


theorem posDef {f : ℂ → Mat r} (hf : ∀ y ∈ closedBall x (radius n), ContinuousAt f y)
    (hp : ∀ y ∈ ball x (radius n), (f y).PosDef) : (avg f n x).PosDef := by
  have ha : (avg f n x).IsHermitian :=
    (map_avg adj hf).symm.trans (avg_congr (fun y hy => (hp y hy).isHermitian))
  apply PosDef.of_dotProduct_mulVec_pos ha
  intro v hv
  let R := Complex.reCLM.comp (pairing v)
  let I := Complex.imCLM.comp (pairing v)
  have h (y) (hy : y ∈ ball x (radius n)) := (hp y hy).dotProduct_mulVec_pos hv
  have hr : 0 < R (avg f n x) := by
    refine lt_of_lt_of_le ?_ (map_avg R hf).le
    exact positive (fun y hy => R.continuous.continuousAt.comp (hf y hy)) (fun y hy => (h y hy).1)
  have hi : I (avg f n x) = 0 := by
    refine (map_avg I hf).symm.trans ((avg_congr (f := I ∘ f) (g := fun _ => (0 : ℝ))
      (fun y hy => (h y hy).2.symm)).trans ?_)
    change (∫ w, weight n w • (0 : ℝ)) = 0
    simp
  exact ⟨hr,hi.symm⟩

end
end ZilberPink.Energy.TrialSmooth
