import ZilberPink.TransvectionIrreducible
import ZilberPink.TransvectionIndex
import ZilberPink.AdjointTraceShort

/-!
# The rank-two positive-index test does not require irreducibility
-/

namespace ZilberPink.Coordinates

open Arithmetic Set Trace
noncomputable section

namespace Variation

variable {X B : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X} {α : B → MulAut (M.LoopCompletion x)}

theorem finite_dyadic_of_finite_monodromy (hs : M.Smooth) (ha : ∀ b, Continuous (α b))
    (h : (V.monodromyGroup x : Set (RationalChange r)).Finite) :
    (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite := by
  letI : Finite (V.monodromyGroup x) := h.to_subtype
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices x
  have he : (range (V.dyadicPi x)).Finite := by
    rw [dyadicPi,range_dyadic,V.integerPi_cast_range x ℚ_[2] R hR,(finite_range _).isClosed.closure_eq]
    exact finite_range _
  refine V.finite_dyadic_of_values ha hs fun _ => (he.image Matrix.trace).subset ?_
  rintro _ ⟨b,rfl⟩
  exact ⟨_,mem_range_self _,rfl⟩

end Variation

namespace AffineLine

variable {P : Finset ℂ} {x : Space P} (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) (V : Variation (model P) 2)

theorem finite_traceOrbit_two_of_index (hr : 0 < rigidityIndex V x) :
    (traceOrbit (galoisAction hP hx) (matrixTrace (V.dyadicPi x))).Finite := by
  by_cases h : (V.monodromyGroup x : Set (RationalChange 2)).Finite
  · exact V.finite_dyadic_of_finite_monodromy (smooth P) (galoisAction_apply_continuous hP hx) h
  exact finite_traceOrbit_of_index hP hx V (V.irreducible_two_of_infinite (smooth P) x h) hr

end AffineLine
end
end ZilberPink.Coordinates
