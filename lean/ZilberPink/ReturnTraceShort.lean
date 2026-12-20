import ZilberPink.ReturnTraceOne
import ZilberPink.YFBounded

/-!
# Short ordinary monodromy traces detect arithmetic descent

The alphabet generates the fundamental group as a monoid.
The length test counts letters of that alphabet.
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Set Coordinates FilteredLine AffineLine PathCover Infinitesimal
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r} {x : punctured P}
    {S : Set (Path x x)} (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (C : Realization V A)
    (ha : LogarithmicEnds P A) (hs : Generates S) (hx : IsAlgebraic ℚ x.val)

private def loop (g : FundamentalGroup (punctured P) x) : Path x x :=
  (Path.Homotopic.Quotient.mk_surjective g.toPath).choose

private theorem loop_mk (g : FundamentalGroup (punctured P) x) :
    FundamentalGroup.fromPath (.mk (loop g)) = g := (Path.Homotopic.Quotient.mk_surjective g.toPath).choose_spec

def shortLoops (S : Set (Path x x)) (r : ℕ) : Set (Path x x) :=
  loop '' Energy.tests ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) (2 * r ^ 2)

theorem finite_shortLoops (hS : S.Finite) (r : ℕ) : (shortLoops S r).Finite :=
  (Energy.finite_tests (hS.image _) _).image _

def TraceMatch (V : Variation (model P) r) (S : Set (Path x x)) (B : ℂ → Mat r) : Prop :=
  ∀ γ ∈ shortLoops S r, (returnMatrix B γ 1).trace = (V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace

theorem return_trace {D : Set ℂ} {x : D} {B : ℂ → Mat r} (hB : AnalyticOnNhd ℂ B D)
    {L : Mat r} (hd : L.det ≠ 0) (γ : Path x x) :
    (returnMatrix B γ L).trace = (returnMatrix B γ 1).trace := by
  simpa only [returnRep_loop] using returnRep_trace hB x hd (.fromPath (.mk γ))

include hp C ha hs in
theorem trace_of_arithmetic (h : ArithmeticConnection V) (σ : ArithmeticAut) (γ : Path x x) :
    (returnMatrix (conjugate σ A) γ 1).trace = (V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace := by
  have ht : Generates (univ : Set (Path x x)) :=
    top_unique (hs.ge.trans (Submonoid.closure_mono (image_mono (subset_univ _))))
  obtain ⟨L,hL,hγ⟩ := (iff_all hp C ha ht).mp h σ
  rw [← return_trace (conjugate_analytic hp C ha σ) hL γ,hγ γ (mem_univ _)]

include hp C ha hs hx in
theorem matches_of_short {σ : ArithmeticAut} (he : TraceMatch V S (conjugate σ A)) :
    Matches V S (conjugate σ A) := by
  apply matches_of_trace x C σ hp ha hx S
  refine Energy.trace_eq_of_short _ _ hs ?_
  intro w hw hl
  have hh := he (loop w.prod) (mem_image_of_mem loop ⟨w,hw,hl,rfl⟩)
  rw [loop_mk] at hh
  rw [conjugateRep,returnRep_trace,← loop_mk w.prod,returnRep_loop,loop_mk]
  exact hh

include hp C ha hs hx in
theorem iff_one_short {σ : ArithmeticAut} (hi : IndependentAt P (data A) σ) :
    ArithmeticConnection V ↔ TraceMatch V S (conjugate σ A) :=
  ⟨fun h γ _ => trace_of_arithmetic hp C ha hs h σ γ,
    fun h => (iff_one hp C ha hs hi).mpr (matches_of_short hp C ha hs hx h)⟩

include hp C ha hs hx in
theorem iff_all_short : ArithmeticConnection V ↔ ∀ σ, TraceMatch V S (conjugate σ A) :=
  ⟨fun h σ γ _ => trace_of_arithmetic hp C ha hs h σ γ,
    fun h => (iff_all hp C ha hs).mpr fun σ => matches_of_short hp C ha hs hx (h σ)⟩

end
end ZilberPink.Fuchsian.ConjugateReturn
