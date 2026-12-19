import ZilberPink.ACYHorizontal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Finite sums of logarithmic differentials

Pulling back a polynomial logarithmic differential to a line
gives a sum of simple fractions, with roots counted with
multiplicity. No normal-crossing hypothesis is needed.
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates PrimeChart
open scoped Topology Matrix.Norms.Frobenius

variable {r d : ℕ} {P : Finset ℂ}

private theorem transfer {A B : ℂ → Mat r} (h : LogCoefficients P A) (U : Finset ℂ)
    (he : ∀ z ∉ U, B z = A z) : LogCoefficients P B := by
  constructor
  · intro p hp
    obtain ⟨K,hK⟩ := h.finite p hp
    exact ⟨K,((eventually_off U p).and hK).mono (fun z hz => by rw [he z hz.1]; exact hz.2)⟩
  obtain ⟨C,R,hR⟩ := h.infinite
  obtain ⟨S,hS⟩ := off_large U
  refine ⟨C,max R S,fun z hz => ?_⟩
  rw [he z (hS z ((le_max_right _ _).trans hz))]
  exact hR z ((le_max_left _ _).trans hz)

private theorem multiset_poles (s : Multiset ℂ) (A : Mat r) :
    LogCoefficients P (fun z => (s.map (fun w => 1 / (z-w))).sum • A) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ _ => ⟨0,by simp⟩,0,0,by simp⟩
  | cons a s ih =>
    simpa only [Multiset.map_cons,Multiset.sum_cons,one_div,add_smul] using (LogCoefficients.pole a A).add ih

theorem logCoefficients_derivative (q : Polynomial ℂ) (A : Mat r) :
    LogCoefficients P (fun z => (q.derivative.eval z / q.eval z) • A) := by
  by_cases hq : q = 0
  · simpa [hq] using (multiset_poles (P := P) 0 A)
  refine transfer (multiset_poles q.roots A) q.roots.toFinset fun z hz => ?_
  have hn : q.eval z ≠ 0 := by simpa only [Multiset.mem_toFinset,Polynomial.mem_roots hq,Polynomial.IsRoot] using hz
  exact congrArg (fun c : ℂ => c • A) (Polynomial.Splits.eval_derivative_div_eval_of_ne_zero (IsAlgClosed.splits q) hn)

theorem derivative_along (q : Pol d) (a v : Vec d) (z : ℂ) :
    (along q a v).derivative.eval z = fderiv ℂ (fun x => MvPolynomial.eval x q) (line a v z) v := by
  have ha : AnalyticAt ℂ (fun x => MvPolynomial.eval x q) (line a v z) :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
  have hl : HasDerivAt (line a v) v z := by
    simpa only [one_smul,id_eq,line] using ((hasDerivAt_id z).smul_const v).const_add a
  exact ((along q a v).hasDerivAt z).unique ((ha.differentiableAt.hasFDerivAt.comp_hasDerivAt z hl).congr_of_eventuallyEq
    (.of_forall (eval_along q a v)))

noncomputable def dlog {ι : Type} (s : Finset ι) (q : ι → Pol d) (R : ι → Mat r)
    (x v : Vec d) : Mat r :=
  ∑ i ∈ s, (fderiv ℂ (fun y => MvPolynomial.eval y (q i)) x v / MvPolynomial.eval x (q i)) • R i

theorem logarithmicLines_dlog {ι : Type} (s : Finset ι) (q : ι → Pol d) (R : ι → Mat r)
    (p : Pol d) (a : Vec d) (S : Set (Vec d)) : LogarithmicLines p (dlog s q R) a S := by
  classical
  intro v _
  apply LogCoefficients.logarithmicEnds
  induction s using Finset.induction_on with
  | empty => simpa only [dlog,Finset.sum_empty,Multiset.map_zero,Multiset.sum_zero,zero_smul]
      using multiset_poles (P := punctures p a v) 0 (1 : Mat r)
  | @insert i s hi ih =>
    simpa only [dlog,Finset.sum_insert hi,derivative_along,eval_along] using
      (logCoefficients_derivative (along (q i) a v) (R i)).add ih

theorem regularOn_of_dlog {ι κ : Type} {s : Finset ι} {t : Finset κ} {q : ι → Pol d} {u : κ → Pol d}
    {R : ι → Mat r} {T : κ → Mat r} {p : Pol d} {F : Vec d → Mat r}
    (h : HorizontalOn p (dlog s q R) (dlog t u T) F) : RegularOn p F := by
  by_cases hn : ∃ a, MvPolynomial.eval a p ≠ 0
  · obtain ⟨a,ha⟩ := hn
    exact h.regular ha (not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty)
      (logarithmicLines_dlog s q R p a _) (logarithmicLines_dlog t u T p a _)
  exact ⟨0,0,fun x hx => (hn ⟨x,hx⟩).elim⟩

end ZilberPink.Fuchsian
