import ZilberPink.WeilBandAlgebra
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Continuity of characteristic coefficients in finite dimension -/

namespace ZilberPink.Coordinates.WeilBand

open Filter Matrix Module
open scoped Topology

noncomputable section

theorem continuous_charpoly_coeff {ι : Type*} [DecidableEq ι] [Fintype ι] (k : ℕ) :
    Continuous (fun A : Matrix ι ι ℂ => A.charpoly.coeff k) := by
  let X := Matrix ι ι ℂ
  let A : Matrix ι ι C(X,ℂ) := fun i j => ⟨fun M => M i j,(continuous_apply j).comp (continuous_apply i)⟩
  let f (M : X) : C(X,ℂ) →+* ℂ :=
    { toFun := fun g => g M
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he (M : X) : M.charpoly.coeff k = (A.charpoly.coeff k) M := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff k) (A.charpoly_map (f M))
    simp only [Polynomial.coeff_map] at h
    exact h
  simp only [he]
  exact (A.charpoly.coeff k).continuous

variable {r : ℕ} {T : ℕ → Module.End ℂ (Mat r)}

theorem tendsto_charpoly_coeff (h : ∀ A, Tendsto (fun n => T n A) atTop (𝓝 A)) (k : ℕ) :
    Tendsto (fun n => (T n).charpoly.coeff k) atTop (𝓝 ((1 : Module.End ℂ (Mat r)).charpoly.coeff k)) := by
  classical
  let b := Module.Free.chooseBasis ℂ (Mat r)
  have he : Tendsto (fun n => LinearMap.toMatrix b b (T n)) atTop (𝓝 (LinearMap.toMatrix b b 1)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [LinearMap.toMatrix_apply,Module.End.one_apply]
    exact ((b.coord i).continuous_of_finiteDimensional.tendsto _).comp (h (b j))
  exact ((continuous_charpoly_coeff k).tendsto _).comp he

theorem charpoly_zero_ne : (1 : Module.End ℂ (Mat r)).charpoly.coeff 0 ≠ 0 := by
  rw [LinearMap.charpoly_def,LinearMap.toMatrix_one,Polynomial.coeff_zero_eq_eval_zero,Matrix.eval_charpoly,map_zero,zero_sub,det_neg,det_one,mul_one]
  exact pow_ne_zero _ (by norm_num)

end
end ZilberPink.Coordinates.WeilBand
