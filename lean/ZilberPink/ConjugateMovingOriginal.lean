import ZilberPink.ConjugateMovingBracket
import ZilberPink.ReturnTraceCountable
import ZilberPink.AdjointTraceValues
import ZilberPink.AlgebraicScalarDensity

/-!
# Arithmeticity of the moving system implies arithmeticity of the original connection

Changing the reference to an arbitrary algebraic ordinary point
keeps the based returns inside the original algebraic monodromy.
The comparison on the moving system lies in the bracket group.
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates Infinitesimal AffineLine PathCover FilteredLine ConjugateReturn
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}

private theorem based_le (V : Variation (model P) r) (z y : Space P) :
    (V.based (smooth P) z).algebraicMonodromy y ⊆ V.algebraicMonodromy z := by
  apply matrixClosure_le _ (V.rational_algebraicMonodromy z)
  rintro _ ⟨γ,rfl⟩
  apply mem_matrixClosure
  rw [Variation.based,(V.originalLattice z).transportChange,Variation.ReferenceLattice.marking,
    show (V.originalLattice z).e = 1 from rfl,one_mul]
  exact V.reference_loop z γ

variable (D : V.MonodromySplit (smooth P) z) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)

include hp in
theorem ArithmeticConnection.of_presentation {a : Fin D.s → ℤ} {U : FilteredLine.Data D.s}
    (h : Presents D a U) (hu : Defined P U) : ArithmeticConnection V := by
  obtain ⟨_,ht,R,_,hb⟩ := h
  obtain ⟨w,hw,hx⟩ := Specialization.algebraic_near (coord z) ((isOpen_punctured P).mem_nhds (coord_notMem z))
  let x : punctured P := ⟨w,hw⟩
  obtain ⟨A,C,_,ha,_⟩ := V.exists_regular_realization
  let C' := C.based (smooth P) z
  obtain ⟨S,_,hs⟩ := exists_generating_loops P x
  apply (iff_countable_short hp C ha hs hx).mpr
  intro γ _
  let T := returnMatrix (U none) γ (initial x R)
  apply (D.finite_adjoint_values T).countable.mono
  rintro _ ⟨σ,rfl⟩
  let L := ConjugateReturn.comparison x R σ
  have hL : L ∈ D.E.bracketGroup := comparison_bracket x σ hp hx D R hu hb
  refine ⟨D.traceFiber T L,⟨L,hL,rfl⟩,loop x C' σ γ,?_,loop x R σ γ,loop_det x R σ hp ht hx γ,
    loop_comparison x R σ hp ht (hu none) γ,loop_acts x C σ hp ha hx D R ht γ,?_⟩
  · exact based_le V z _ (return_mem_monodromy x C' σ hp ha hx γ)
  exact return_trace (conjugate_analytic hp C ha σ) (initial_map_det x C' σ) γ

include hp in
theorem FilteredLine.arithmetic_iff_original :
    (∃ T, Presents D D.moving.variation.label T ∧ Defined P T) ↔ ArithmeticConnection V :=
  ⟨fun ⟨_,h,hu⟩ => .of_presentation D hp h hu,fun h => h.presentation hp D⟩

include hp in
theorem ArithmeticConnection.iff_moving : ArithmeticConnection V ↔ ArithmeticConnection D.moving.variation :=
  (arithmetic_iff_original D hp).symm.trans (arithmetic_iff_connection D hp)

end
end ZilberPink.Fuchsian
