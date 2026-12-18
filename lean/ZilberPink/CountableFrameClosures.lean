import ZilberPink.FrameClosure
import ZilberPink.Generic
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Holomorphic germs in countably many Zariski closures

A countable covering by relative Zariski closed sets forces a
holomorphic germ of invertible frames to lie in one of them.
The individual sets may use arbitrarily many defining equations.
-/

namespace ZilberPink.Coordinates

open Filter MvPolynomial
open scoped Topology

/-- For a finite family one may first form the union and then take
Zariski closure. -/
theorem mem_frameClosure_iUnion_iff {J : Type} [Finite J] {r : ℕ}
    (S : J → Set (Mat r)) (B : Mat r) :
    B ∈ frameClosure (⋃ j, S j) ↔ ∃ j, B ∈ frameClosure (S j) := by
  classical
  constructor
  · intro h
    by_contra! hn
    letI := Fintype.ofFinite J
    have he (j : J) : ∃ p : MvPolynomial (Fin r × Fin r) ℂ,
        (∀ A ∈ S j, eval (fun ij => A ij.1 ij.2) p = 0) ∧
          eval (fun ij => B ij.1 ij.2) p ≠ 0 := by
      by_contra! hz
      exact hn j ⟨h.1, hz⟩
    choose p hz hne using he
    have hprod := h.2 (∏ j, p j) (by
      intro A hA
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hz j A hj))
    rw [map_prod] at hprod
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hne j) hprod
  · rintro ⟨j, hd, h⟩
    exact ⟨hd, fun p hp => h p (fun A hA => hp A (Set.mem_iUnion_of_mem j hA))⟩

variable {I : Type} [Countable I] {r d : ℕ} {F : Vec d → Mat r}

/-- One member of the covering contains the entire germ. -/
theorem exists_eventually_mem_frameClosure {S : I → Set (Mat r)}
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (h : ∀ᶠ t in 𝓝 0, ∃ i, F t ∈ frameClosure (S i)) :
    ∃ i, ∀ᶠ t in 𝓝 0, F t ∈ frameClosure (S i) := by
  classical
  have han : ∀ᶠ t in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun x => F x i j) t :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hF i j).eventually_analyticAt
  obtain ⟨ε, hε, hall⟩ := Metric.mem_nhds_iff.mp (han.and h)
  let U := Metric.ball (0 : Vec d) ε
  let entries := fun (t : Vec d) (ij : Fin r × Fin r) => F t ij.1 ij.2
  let test (i : I) (p : MvPolynomial (Fin r × Fin r) ℂ) (t : Vec d) :=
    if ∀ A ∈ S i, eval (fun ij => A ij.1 ij.2) p = 0 then eval (entries t) p else 0
  have ht (i p) : AnalyticOnNhd ℝ (test i p) U := by
    unfold test
    split
    · have he (ij) : AnalyticOnNhd ℂ (fun t => entries t ij) U :=
        fun t h => (hall h).1 ij.1 ij.2
      have hp := AnalyticOnNhd.aeval_mvPolynomial (f := entries) he p
      simp only [MvPolynomial.aeval_eq_eval] at hp
      exact fun t h => (hp t h).restrictScalars
    · exact fun _ _ => analyticAt_const
  have : Nonempty U := ⟨⟨0, Metric.mem_ball_self hε⟩⟩
  obtain ⟨x, hx⟩ := (dense_common_vanishing Metric.isOpen_ball
    (Metric.isConnected_ball hε).isPreconnected test ht).nonempty
  obtain ⟨i, hi⟩ := (hall x.property).2
  have hz (p) : test i p x = 0 := by
    unfold test
    split
    · exact hi.2 p (by assumption)
    · rfl
  refine ⟨i, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hε] with t ht'
  obtain ⟨_, hu⟩ := (hall ht').2
  refine ⟨hu.1, fun p hp => ?_⟩
  simpa only [test, if_pos hp] using hx i hz t ht' p

end ZilberPink.Coordinates
