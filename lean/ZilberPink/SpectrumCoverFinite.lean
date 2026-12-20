import ZilberPink.SpectrumCoverRank

/-!
# Finitely many systems per real configuration, across all lattice ranks
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites
open TubeModel SeparatedSpectrum

variable {s d l : ℕ} {ε : ℕ → ℕ → ℝ} {c : ℕ → ℝ}

theorem RankTargets.exists_site (h : RankTargets l ε P s) :
    ∃ z ∈ P, 0 < z.re ∧ z.re < 1 := by
  have hn := h.2.1
  unfold RankBound at hn
  push Not at hn
  obtain ⟨a,ha,hb⟩ := hn
  let z := a 0
  have ht : ¬ IsAlgebraic ℚ z := hb.transcendental 0
  have hz : z ∈ P := ha 0
  have hi := h.1.1.2.2.1 z hz
  refine ⟨z,hz,lt_of_le_of_ne (h.1.2 z hz).1 ?_,lt_of_le_of_ne (h.1.2 z hz).2 ?_⟩
  · intro he
    have : z = 0 := Complex.ext he.symm hi
    exact ht (this.symm ▸ isAlgebraic_zero)
  · intro he
    have : z = 1 := Complex.ext he hi
    exact ht (this.symm ▸ isAlgebraic_one)

theorem RankTargets.rank_lt (h : RankTargets l (inversePower c d) P s) (hd : 0 < d)
    {z : ℂ} (hz : z ∈ P) (hu : 0 < z.re) (hv : z.re < 1) :
    1+(s:ℝ) < c P.card / z.re := by
  have ht : z.re < c P.card / (1+(s:ℝ))^d := by
    simpa only [inversePower,Complex.one_re,mul_one] using h.2.2 z hz 1 h.1.1.2.1 hv
  have he : 1+(s:ℝ) ≤ (1+(s:ℝ))^d := by
    simpa only [pow_one] using pow_le_pow_right₀ (by simp : 1 ≤ 1+(s:ℝ)) (show 1 ≤ d from hd)
  apply (lt_div_iff₀ hu).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left he hu.le).trans_lt ((lt_div_iff₀ (by positivity)).mp ht)

theorem finite_testedRanks (P : Finset ℂ) (l : ℕ) (c : ℕ → ℝ) (hd : 0 < d) :
    {s | RankTargets l (inversePower c d) P s}.Finite := by
  rcases ({s | RankTargets l (inversePower c d) P s} : Set ℕ).eq_empty_or_nonempty with he|⟨s,hs⟩
  · rw [he];exact finite_empty
  obtain ⟨z,hz,hu,hv⟩ := RankTargets.exists_site hs
  obtain ⟨N,hN⟩ := exists_nat_gt (c P.card / z.re)
  apply (Finset.range N).finite_toSet.subset
  intro n hn
  have ht := (RankTargets.rank_lt hn hd hz hu hv).trans hN
  exact Finset.mem_range.mpr (Nat.cast_lt.mp (by linarith only [ht] : (n:ℝ) < N))

def testedSystems (l : ℕ) (ε : ℕ → ℕ → ℝ) (P : Finset ℂ) : Set (Σ s, Variation (model P) s) :=
  {U | RankTargets l ε P U.1 ∧ U.2 ∈ adjointList P U.1}

theorem finite_testedSystems (P : Finset ℂ) (l : ℕ) (c : ℕ → ℝ) (hd : 0 < d) :
    (testedSystems l (inversePower c d) P).Finite := by
  let f (s : ℕ) (V : Variation (model P) s) : Σ n, Variation (model P) n := ⟨s,V⟩
  apply ((finite_testedRanks P l c hd).biUnion fun s _ => (adjointList P s).finite_toSet.image (f s)).subset
  rintro ⟨s,V⟩ ⟨hs,hV⟩
  exact mem_iUnion₂.mpr ⟨s,hs,V,hV,rfl⟩

/-- The list has finite size even when all ranks are included. -/
def testList (P : Finset ℂ) : Finset (Σ s, Variation (model P) s) :=
  (finite_testedSystems P 1 (fun _ => 1) (d:=1) (by decide)).toFinset

theorem mem_testList (V : Variation (model P) s) :
    Sigma.mk s V ∈ testList P ↔
      InUnit P ∧ ¬ RankBound P 1 ∧ Spaced (1/(1+(s:ℝ))) P ∧ V ∈ adjointList P s := by
  simp only [testList,Finite.mem_toFinset,testedSystems,mem_setOf_eq,RankTargets,Targets,inversePower,
    pow_one,and_assoc]

theorem integral_iff_finiteLists :
    IntegralConjugateTraces ↔ ∀ P, ∀ U ∈ testList P, HasRealSamples U.2 (defaultMark P) := by
  rw [integral_iff_rankSamples 1 (admissible_inversePower (c:=fun _ => 1) (fun _ => zero_lt_one) 1)]
  simp only [testList,Finite.mem_toFinset]
  constructor
  · rintro h P ⟨s,V⟩ ⟨hs,hV⟩
    exact h P s hs V hV
  exact fun h P s hs V hV => h P ⟨s,V⟩ ⟨hs,hV⟩

end RealSites
end
end ZilberPink.ScottMotion
