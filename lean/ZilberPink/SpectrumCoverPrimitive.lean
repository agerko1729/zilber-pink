import ZilberPink.SpectrumCoverFinite
import ZilberPink.PrimitiveMotionList

/-!
# Real configuration tests using only rationally irreducible monodromy
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites
open TubeModel SeparatedSpectrum

variable {s t d l : ℕ} {ε : ℕ → ℕ → ℝ} {c : ℕ → ℝ}

theorem RankTargets.lower (h : RankTargets l ε P s) (he : ε P.card s ≤ ε P.card t) :
    RankTargets l ε P t := by
  refine ⟨h.1,h.2.1,fun x hx y hy hxy => ?_⟩
  exact (h.2.2 x hx y hy hxy).trans_le (mul_le_mul_of_nonneg_right he (h.1.2 y hy).1)

theorem antitone_inversePower (hc : ∀ k, 0 < c k) (d k : ℕ) : Antitone (inversePower c d k) := by
  intro i j hij
  unfold inversePower
  have hn := (hc k).le
  gcongr

def IrreducibleTraceTest (l : ℕ) (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ P s, RankTargets l ε P s → ∀ V ∈ PrimitiveMotion.representatives P (defaultMark P) s,
    OmitsDisks V (defaultMark P)

theorem integral_iff_irreducibleTraces (l : ℕ) (hε : Admissible ε) (hm : ∀ k, Antitone (ε k)) :
    IntegralConjugateTraces ↔ IrreducibleTraceTest l ε := by
  constructor
  · intro h P _ _ V _
    exact (traceTest_iff_all.mp (traceTest_iff_integral.mpr h) P).omits V _
  intro h
  apply (integral_iff_rankTraces l hε).mpr
  intro P s hs V hV
  let x := defaultMark P
  have ht : PrimitiveMotion.BoundedTest P x s := fun t ht => h P t (hs.lower (hm _ ht))
  obtain ⟨_,_,D,hD⟩ := adjointList_subset P s hV
  have he : s = D.s := V.rank_eq_of_loop_trace D.moving.variation (ClosedFamily.mark x) (hD _)
  exact (PrimitiveMotion.boundedTest_iff s).mp ht s V (D.rank_eq.symm.trans he.symm).le

def primitiveSystems (l : ℕ) (ε : ℕ → ℕ → ℝ) (P : Finset ℂ) : Set (Σ s, Variation (model P) s) :=
  {U | RankTargets l ε P U.1 ∧ U.2 ∈ PrimitiveMotion.representatives P (defaultMark P) U.1}

theorem finite_primitiveSystems (P : Finset ℂ) (l : ℕ) (c : ℕ → ℝ) (hd : 0 < d) :
    (primitiveSystems l (inversePower c d) P).Finite := by
  let f (s : ℕ) (V : Variation (model P) s) : Σ n, Variation (model P) n := ⟨s,V⟩
  apply ((finite_testedRanks P l c hd).biUnion fun s _ =>
    (PrimitiveMotion.representatives P (defaultMark P) s).finite_toSet.image (f s)).subset
  rintro ⟨s,V⟩ ⟨hs,hV⟩
  exact mem_iUnion₂.mpr ⟨s,hs,V,hV,rfl⟩

def primitiveList (P : Finset ℂ) : Finset (Σ s, Variation (model P) s) :=
  (finite_primitiveSystems P 1 (fun _ => 1) (d:=1) (by decide)).toFinset

theorem mem_primitiveList (V : Variation (model P) s) :
    Sigma.mk s V ∈ primitiveList P ↔
      InUnit P ∧ ¬ RankBound P 1 ∧ Spaced (1/(1+(s:ℝ))) P ∧
        V ∈ PrimitiveMotion.representatives P (defaultMark P) s := by
  simp only [primitiveList,Finite.mem_toFinset,primitiveSystems,mem_setOf_eq,RankTargets,Targets,inversePower,
    pow_one,and_assoc]

theorem primitiveList_systems {U : Σ s, Variation (model P) s} (h : U ∈ primitiveList P) :
    U.2 ∈ PrimitiveMotion.systems P (defaultMark P) U.1 :=
  PrimitiveMotion.representatives_subset P (defaultMark P) U.1 ((mem_primitiveList U.2).mp h).2.2.2

theorem integral_iff_primitiveSamples :
    IntegralConjugateTraces ↔ ∀ P, ∀ U ∈ primitiveList P, HasRealSamples U.2 (defaultMark P) := by
  have hc : ∀ _ : ℕ, (0:ℝ) < 1 := fun _ => zero_lt_one
  rw [integral_iff_irreducibleTraces 1 (admissible_inversePower (c:=fun _ => 1) hc 1)
    (antitone_inversePower hc 1)]
  simp only [primitiveList,Finite.mem_toFinset,hasRealSamples_iff (defaultMark_algebraic _)]
  constructor
  · rintro h P ⟨s,V⟩ ⟨hs,hV⟩
    exact h P s hs V hV
  exact fun h P s hs V hV => h P ⟨s,V⟩ ⟨hs,hV⟩

end RealSites
end
end ZilberPink.ScottMotion
