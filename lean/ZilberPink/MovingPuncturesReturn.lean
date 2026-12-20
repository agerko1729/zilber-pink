import ZilberPink.MovingPuncturesFixed
import ZilberPink.ConjugateClosureDetector

/-!
# Returns after conjugating both the connection and the punctures
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Coordinates Tensor Infinitesimal AffineLine PathCover
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (x : punctured P) (C : Realization V A) (σ : ArithmeticAut)
    (ha : LogarithmicEnds P A)

include ha in
theorem moving_mem_monodromy {Q : Finset ℂ} {y : punctured Q} (hQ : P.image σ ⊆ Q) (hy : σ x.val = y.val)
    (hB : AnalyticOnNhd ℂ (conjugate σ A) (punctured Q)) (γ : Path y y) :
    returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix (initial x C)) ∈ V.algebraicMonodromy (of x.val x.property) := by
  let z := of x.val x.property
  have hA : AnalyticOnNhd ℂ A (punctured P) := fun _ ht => C.analytic_connection ht
  have hL := initial_map_det x C σ
  obtain ⟨D⟩ := exists_lineDetector (V.rational_algebraicMonodromy z)
  apply D.mem_of_squareAction
  · rw [returnMatrix_eq_transport hB,det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hL)).ne_zero (transported_det hB γ hL)
  have hh (δ : Path x x) : (D.squareAction.F (returnMatrix A δ (initial x C))).mulVec D.squareVector = D.squareVector := by
    rw [initial,C.returnMatrix_eq_betti δ,V.loopMatrices_path]
    let e := δ.map (classicalLine P).continuous
    exact D.squareAction_fixed (V.transportChange_integral e) (mem_matrixClosure (V.monodromyGroup z) ⟨e,rfl⟩)
  have he := D.squareAction.preserves_moving (initial_det x C) hA ha σ hQ hy hB D.squareVector hh γ
  rwa [D.squareVector_map] at he

end
end ZilberPink.Fuchsian.ConjugateReturn
