import ZilberPink.ConjugateClosureFixed
import ZilberPink.ConjugateClosureDetector

/-!
# The normalized ordinary returns of conjugates lie in the original algebraic monodromy group
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Coordinates Tensor Infinitesimal AffineLine PathCover
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (x : punctured P) (C : Realization V A) (σ : ArithmeticAut)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A) (hx : IsAlgebraic ℚ x.val)

include hp ha hx in
theorem return_mem_monodromy (γ : Path x x) :
    returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix (initial x C)) ∈ V.algebraicMonodromy (of x.val x.property) := by
  let z := of x.val x.property
  have hA : AnalyticOnNhd ℂ A (punctured P) := fun _ ht => C.analytic_connection ht
  have hB := conjugate_analytic hp C ha σ
  have hL := initial_map_det x C σ
  obtain ⟨D⟩ := exists_lineDetector (V.rational_algebraicMonodromy z)
  apply D.mem_of_squareAction
  · rw [returnMatrix_eq_transport hB,det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hL)).ne_zero (transported_det hB γ hL)
  have hh (δ : Path x x) : (D.squareAction.F (returnMatrix A δ (initial x C))).mulVec D.squareVector = D.squareVector := by
    rw [initial,C.returnMatrix_eq_betti δ,V.loopMatrices_path]
    let e := δ.map (classicalLine P).continuous
    exact D.squareAction_fixed (V.transportChange_integral e) (mem_matrixClosure (V.monodromyGroup z) ⟨e,rfl⟩)
  have he := D.squareAction.preserves hp hx (initial_det x C) hA ha σ hB D.squareVector hh γ
  rwa [D.squareVector_map] at he

include hx in
theorem conjugateRep_mem (g : FundamentalGroup (punctured P) x) :
    conjugateRep x C σ hp ha g ∈ V.algebraicMonodromy (of x.val x.property) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  rw [conjugateRep,returnRep_loop]
  exact return_mem_monodromy x C σ hp ha hx γ

end
end ZilberPink.Fuchsian.ConjugateReturn
