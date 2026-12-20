import ZilberPink.ReturnTraceEqual
import ZilberPink.ReturnTraceCommutant
import ZilberPink.CharacterVariation
import ZilberPink.FramedReturnsConjugacy

/-!
# Recovering a common marking from a scalar character

At an algebraic base point, the conjugate matrix span is contained
in the original semisimple matrix span. Equality of characters then
implies that the two representations are isomorphic.
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Set Coordinates FilteredLine AffineLine PathCover Infinitesimal
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (x : punctured P) (C : Realization V A) (σ : ArithmeticAut)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A)

local notation "ρ" => V.loopMatrices (classicalLine P) x

theorem conjugate_span_le (hx : IsAlgebraic ℚ x.val) :
    Submodule.span ℂ (range (conjugateRep x C σ hp ha)) ≤ Submodule.span ℂ (range ρ) := by
  haveI : (Arithmetic.matrixRep ρ).IsSemisimpleRepresentation := Energy.Characters.semi_loops ⟨P,x⟩ V
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,rfl⟩
  exact Arithmetic.matrix_mem_span_of_commutant ρ _ fun T h => commutant x C σ hp ha hx T h g

theorem matches_of_trace (hx : IsAlgebraic ℚ x.val) (S : Set (Path x x))
    (he : ∀ g, (conjugateRep x C σ hp ha g).trace = (ρ g).trace) :
    Matches V S (conjugate σ A) := by
  haveI : (Arithmetic.matrixRep ρ).IsSemisimpleRepresentation := Energy.Characters.semi_loops ⟨P,x⟩ V
  obtain ⟨H,hd,hH⟩ := Arithmetic.matrix_match_of_trace ρ _ (fun g => (he g).symm)
    (conjugate_span_le x C σ hp ha hx)
  let M := σ.toRingHom.mapMatrix (initial x C)
  refine ⟨M * H,by rw [det_mul]; exact mul_ne_zero (initial_map_det x C σ) hd,fun γ _ => ?_⟩
  have ht := hH (.fromPath (.mk γ))
  rw [conjugateRep,returnRep_loop] at ht
  rw [returnMatrix_mul (fun t => conjugate_analytic hp C ha σ _ (γ t).property) _ _ hd,
    mul_assoc,ht,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]

end
end ZilberPink.Fuchsian.ConjugateReturn
