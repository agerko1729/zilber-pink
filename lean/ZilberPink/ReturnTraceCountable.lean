import ZilberPink.ReturnTraceShort
import ZilberPink.ReturnTraceFamily
import ZilberPink.ConjugateReturnAlgebraic

/-!
# Countability of ordinary character values suffices for descent

Only the scalar trace on each tested loop is used. The initial
comparison frames and conjugated systems are unrestricted.
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Set Coordinates FilteredLine AffineLine PathCover Infinitesimal
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r} {x : punctured P}
    {S : Set (Path x x)} (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (C : Realization V A)
    (ha : LogarithmicEnds P A) (hs : Generates S) (hx : IsAlgebraic ℚ x.val)

def traceValues (A : ℂ → Mat r) (γ : Path x x) : Set ℂ :=
  range fun σ : ArithmeticAut => (returnMatrix (conjugate σ A) γ 1).trace

include hp C ha in
theorem trace_family (γ : Path x x) :
    ∃ (n : ℕ) (y : Coeffs r n → ℂ) (f : (Coeffs r n → ℂ) → ℂ), (∀ u, AnalyticAt ℂ f u) ∧
      f y = (V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace ∧
      ∀ σ : ArithmeticAut, f (σ ∘ y) = (returnMatrix (conjugate σ A) γ 1).trace := by
  obtain ⟨e,n,y,hy⟩ := FilteredLine.exists_family P (data A) (data_regular (C.regular_of_logarithmicEnds ha))
  let f (u : Coeffs r n → ℂ) := (returnMatrix (family P e u none) γ 1).trace
  have hf (u : Coeffs r n → ℂ) : AnalyticOnNhd ℂ (family P e u none) (punctured P) :=
    fun z hz => (analytic_family P e u hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  refine ⟨n,y,f,analytic_trace_family P e γ,?_,fun σ => ?_⟩
  · have hA : AnalyticOnNhd ℂ A (punctured P) := fun z hz => C.analytic_connection hz
    have ht := return_eq_off hA (hf y) (hy none) γ
    unfold f
    rw [← ht,← return_trace hA (initial_det x C) γ,initial,C.returnMatrix_eq_betti γ]
  have he (z) (hz : z ∉ P) : conjugate σ A z = family P e (σ ∘ y) none z := by
    rw [← conjugate_family P e y hp,conjugate,conjugate,← hy none _ (off_arithmetic hp σ.symm hz)]
    rfl
  exact congrArg Matrix.trace (return_eq_off (conjugate_analytic hp C ha σ) (hf _) he γ).symm

include hp C ha in
theorem trace_of_countable (γ : Path x x) (hc : (traceValues A γ).Countable) (σ : ArithmeticAut) :
    (returnMatrix (conjugate σ A) γ 1).trace = (V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace := by
  obtain ⟨n,y,f,hf,h₀,he⟩ := trace_family hp C ha γ
  have ht : (range fun τ : ArithmeticAut => f (τ ∘ y)).Countable := by simpa only [he,traceValues] using hc
  rw [← he σ,GaugeDescent.constant_of_countable_values y hf ht σ,h₀]

include hp C ha hs in
theorem values_of_arithmetic (h : ArithmeticConnection V) (γ : Path x x) :
    traceValues A γ ⊆ {(V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace} := by
  rintro _ ⟨σ,rfl⟩
  exact trace_of_arithmetic hp C ha hs h σ γ

include hp C ha hs hx in
theorem iff_countable_short : ArithmeticConnection V ↔ ∀ γ ∈ shortLoops S r, (traceValues A γ).Countable :=
  ⟨fun h γ _ => (countable_singleton _).mono (values_of_arithmetic hp C ha hs h γ),
    fun h => (iff_all_short hp C ha hs hx).mpr fun σ γ hγ => trace_of_countable hp C ha γ (h γ hγ) σ⟩

include hp C ha hs hx in
theorem iff_algebraic_short : ArithmeticConnection V ↔
    ∀ γ ∈ shortLoops S r, ∀ σ, IsAlgebraic ℚ (returnMatrix (conjugate σ A) γ 1).trace := by
  constructor
  · intro h γ _ σ
    rw [trace_of_arithmetic hp C ha hs h σ γ]
    obtain ⟨U,hU⟩ := V.loopMatrices_integral (classicalLine P) x (.fromPath (.mk γ))
    rw [← hU]
    change IsAlgebraic ℚ (∑ i, (U i i : ℂ))
    rw [← Int.cast_sum]
    change IsAlgebraic ℚ (U.trace : ℂ)
    simpa using isAlgebraic_algebraMap (A := ℂ) (U.trace : ℚ)
  intro h
  apply (iff_countable_short hp C ha hs hx).mpr
  intro γ hγ
  refine (countable_iUnion fun i => (HeightBox.scalars_finite i).countable).mono ?_
  rintro _ ⟨σ,rfl⟩
  exact mem_iUnion.mpr ((HeightBox.exists_scalars_iff _).mpr (h γ hγ σ))

end
end ZilberPink.Fuchsian.ConjugateReturn
