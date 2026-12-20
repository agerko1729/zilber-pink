import ZilberPink.StrataTubeCut
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# The parameter coordinates of a specialization chart are algebraically independent
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open MvPolynomial
private abbrev K := ↥(algebraicClosure ℚ ℂ)

theorem independent_chart {u : Vec n} (C : Specialization.Chart u d) :
    AlgebraicIndependent ℚ (u ∘ C.idx) := by
  let x := u ∘ C.idx
  have hz (p : MvPolynomial (Fin d) K) (hp : aeval x p = 0) : p = 0 := by
    let q := MvPolynomial.map (algebraMap K ℂ) p
    have h : ∀ᶠ t in 𝓝 (0 : Vec d), eval (x+t) q = 0 := by
      filter_upwards [C.lands,C.coords] with t ht hc
      have hi := specializes_proj C.idx ht p hp
      rw [hc,eval₂_eq_eval_map] at hi
      exact hi
    have ha : AnalyticOnNhd ℂ (fun t : Vec d => eval (x+t) q) univ := by
      intro t _
      have he : AnalyticAt ℂ (fun t : Vec d => x+t) t := analyticAt_const.add analyticAt_id
      exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp he) q
    have he := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const
      isPreconnected_univ (mem_univ (0 : Vec d)) h
    have hq : q = 0 := by
      apply MvPolynomial.funext
      intro v
      simpa only [add_sub_cancel,map_zero] using he (mem_univ (v-x))
    exact MvPolynomial.map_injective _ (algebraMap K ℂ).injective (hq.trans (map_zero _).symm)
  have h : AlgebraicIndependent K x := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    intro a b he
    exact sub_eq_zero.mp (hz (a-b) (by rw [map_sub,he,sub_self]))
  exact h.restrictScalars (algebraMap ℚ K).injective

/-- Transcendence degree at most k, expressed on tuples in P. -/
def RankBound (P : Finset ℂ) (k : ℕ) : Prop :=
  ∀ a : Vec (k+1), (∀ i, a i ∈ P) → ¬ AlgebraicIndependent ℚ a

theorem RankBound.chart (h : RankBound P k) (C : Specialization.Chart (numbered P) d) : d ≤ k := by
  by_contra! hd
  let j : Fin (k+1) ↪ Fin d := Fin.castLEEmb hd
  let a := numbered P ∘ C.idx
  exact h (a ∘ j) (fun i => (numbering P (C.idx (j i))).property) ((independent_chart C).comp j j.injective)

end TubeModel
end
end ZilberPink.Coordinates
