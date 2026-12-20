import ZilberPink.SpectrumCoverDecay
import ZilberPink.SpectrumCoverDegree
import ZilberPink.SpectrumCoverCriterion

/-!
# Real punctures with a spacing requirement depending on the tested rank
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites
open Filter TubeModel SeparatedSpectrum

theorem Normalized.pass_power {n : ℕ} (h : Normalized P) (hn : 0 < n) :
    Belyi.Pass (Polynomial.X^n) (P : Set ℂ) (RealSites.raised P n : Set ℂ) := by
  refine ⟨by simpa using hn,?_⟩
  rintro _ ⟨z,hz|hz,rfl⟩
  · simp only [Belyi.value,map_pow,Polynomial.aeval_X]
    exact Finset.mem_image_of_mem _ hz
  have he : z = 0 := by
    by_contra hh
    change Belyi.value (Polynomial.X^n).derivative z = 0 at hz
    simp [Belyi.value,Polynomial.derivative_pow,hh,hn.ne'] at hz
  simp only [Belyi.value,map_pow,Polynomial.aeval_X,he,zero_pow hn.ne']
  exact (h.raised hn).1

theorem omits_of_rank_limit {r : ℕ} (V : Variation (model P) r)
    (h : ∀ s ≤ r^2, ∀ W ∈ adjointList P s, OmitsDisks W (defaultMark P)) :
    OmitsDisks V (defaultMark P) := by
  let x := defaultMark P
  have hx := defaultMark_algebraic P
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) (ClosedFamily.mark x)
  have hle : D.s ≤ r^2 := by
    have hh := D.E.space.finrank_le
    rw [D.E.finrank_space] at hh
    simpa [pow_two] using hh
  have hm : OmitsDisks D.moving.variation x := by
    refine ((finite_omission_test (adjointSystems P x D.s)).choose_spec.2 x).mpr ?_ _ (moving_mem D)
    exact fun W hW => omitsDisks_iff_readings.mp (h D.s hle W hW)
  exact ((AdjointMotion.countableTraces_iff x D).mpr ((omitsDisks_iff_countable hx).mp hm)).omitsDisks

def RankTraceTest (l : ℕ) (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ P s, RankTargets l ε P s → ∀ V ∈ adjointList P s, OmitsDisks V (defaultMark P)

theorem integral_iff_rankTraces (l : ℕ) {ε : ℕ → ℕ → ℝ} (hε : Admissible ε) :
    IntegralConjugateTraces ↔ RankTraceTest l ε := by
  rw [←traceTest_iff_integral,traceTest_iff_all]
  refine ⟨fun h P _ _ V _ => (h P).omits V _,?_⟩
  intro h P
  apply of_unit _ P
  intro T hT
  obtain ⟨Q,hPQ,hQ,hl⟩ := hT.enlarge l
  apply OmissionTest.restrict (Q:=Q) _ hPQ
  apply (omissionTest_iff_all Q).mpr
  intro r V
  obtain ⟨n,hn,hR⟩ := ((eventually_gt_atTop 0).and (hQ.eventually_rankTargets hl hε r)).exists
  apply omitsDisks_of_pass V _ (hQ.1.pass_power hn)
  intro s hs W
  have hs' : s ≤ n*r := by simpa using hs
  apply omits_of_rank_limit W
  intro b hb
  exact h _ _ (hR _ (hb.trans (Nat.pow_le_pow_left hs' 2)))

def RankSampleTest (l : ℕ) (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ P s, RankTargets l ε P s → ∀ V ∈ adjointList P s, HasRealSamples V (defaultMark P)

theorem integral_iff_rankSamples (l : ℕ) {ε : ℕ → ℕ → ℝ} (hε : Admissible ε) :
    IntegralConjugateTraces ↔ RankSampleTest l ε := by
  rw [integral_iff_rankTraces l hε]
  simp only [RankTraceTest,RankSampleTest,hasRealSamples_iff (defaultMark_algebraic _)]

theorem analyticZilberPink_iff_rational_of_rankSamples {l : ℕ} {ε : ℕ → ℕ → ℝ} (hε : Admissible ε)
    (h : RankSampleTest l ε) : AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces ((integral_iff_rankSamples l hε).mpr h)

end RealSites
end
end ZilberPink.ScottMotion
