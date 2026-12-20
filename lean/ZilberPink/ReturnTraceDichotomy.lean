import ZilberPink.ReturnTraceOrbit
import ZilberPink.ReturnTraceCountable

/-!
# Scalar monodromy of conjugates is constant or dense

Failure of arithmeticity forces one of the short ordinary
traces to vary densely in the complex plane as the coefficient
field is embedded in the complex numbers over the algebraic numbers.
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Set Coordinates FilteredLine AffineLine PathCover Infinitesimal
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r} {x : punctured P}
    {S : Set (Path x x)} (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (C : Realization V A)
    (ha : LogarithmicEnds P A) (hs : Generates S) (hx : IsAlgebraic ℚ x.val)

include hp C ha in
theorem finite_of_nondense (γ : Path x x) (hn : ¬ Dense (traceValues A γ)) : (traceValues A γ).Finite := by
  obtain ⟨n,y,f,hf,_,he⟩ := trace_family hp C ha γ
  have ht := GaugeDescent.finite_of_nondense_values y hf (by simpa only [he,traceValues] using hn)
  simpa only [he,traceValues] using ht

include hp C ha hs hx in
theorem iff_nondense_short : ArithmeticConnection V ↔ ∀ γ ∈ shortLoops S r, ¬ Dense (traceValues A γ) := by
  constructor
  · intro h γ _ hd
    have ht := closure_minimal (values_of_arithmetic hp C ha hs h γ) isClosed_singleton
    exact zero_ne_one ((ht (hd (0:ℂ))).trans (ht (hd 1)).symm)
  intro h
  exact (iff_countable_short hp C ha hs hx).mpr fun γ hγ => (finite_of_nondense hp C ha γ (h γ hγ)).countable

include hp C ha hs hx in
theorem iff_bounded_short : ArithmeticConnection V ↔
    ∀ γ ∈ shortLoops S r, ∃ K : ℝ, ∀ σ, ‖(returnMatrix (conjugate σ A) γ 1).trace‖ ≤ K := by
  constructor
  · intro h γ _
    refine ⟨‖(V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace‖,fun σ => ?_⟩
    rw [trace_of_arithmetic hp C ha hs h σ γ]
  intro h
  apply (iff_nondense_short hp C ha hs hx).mpr
  intro γ hγ hd
  obtain ⟨K,hK⟩ := h γ hγ
  have ht : traceValues A γ ⊆ {z : ℂ | ‖z‖ ≤ K} := by
    rintro _ ⟨σ,rfl⟩
    exact hK σ
  have hh := closure_minimal ht (isClosed_le continuous_norm continuous_const) (hd ((K+1 : ℝ):ℂ))
  change ‖((K+1 : ℝ):ℂ)‖ ≤ K at hh
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  linarith [le_abs_self (K+1)]

include hp C ha hs hx in
theorem iff_real_short : ArithmeticConnection V ↔
    ∀ γ ∈ shortLoops S r, ∀ σ, (returnMatrix (conjugate σ A) γ 1).trace.im = 0 := by
  constructor
  · intro h γ _ σ
    rw [trace_of_arithmetic hp C ha hs h σ γ]
    obtain ⟨U,hU⟩ := V.loopMatrices_integral (classicalLine P) x (.fromPath (.mk γ))
    rw [← hU]
    change (∑ i, (U i i : ℂ)).im = 0
    rw [← Int.cast_sum]
    exact Complex.intCast_im _
  intro h
  apply (iff_nondense_short hp C ha hs hx).mpr
  intro γ hγ hd
  have ht : traceValues A γ ⊆ {z : ℂ | z.im = 0} := by
    rintro _ ⟨σ,rfl⟩
    exact h γ hγ σ
  have hh := closure_minimal ht (isClosed_eq Complex.continuous_im continuous_const) (hd Complex.I)
  exact one_ne_zero hh

include hp C ha hs hx in
theorem exists_dense_trace (hn : ¬ ArithmeticConnection V) :
    ∃ γ ∈ shortLoops S r, Dense (traceValues A γ) ∧ ¬ (traceValues A γ).Countable := by
  have hh := mt (iff_countable_short hp C ha hs hx).mpr hn
  push Not at hh
  obtain ⟨γ,hγ,ht⟩ := hh
  exact ⟨γ,hγ,Classical.byContradiction fun hd => ht (finite_of_nondense hp C ha γ hd).countable,ht⟩

end
end ZilberPink.Fuchsian.ConjugateReturn
