import ZilberPink.UFLocalComponents
import ZilberPink.UFEquations

/-!
# Uniform component bounds on a fixed chart

Bounded-degree equations can be specialized arbitrarily.
Extra fixed equations for the ambient subvariety increase
the degree bound by a constant depending on the chart.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open MvPolynomial Set PrimeChart

variable {n : ℕ}

private def zeros (F : Set (Pol n)) : Set (Vec n) :=
  {x | ∀ p ∈ F, eval x p = 0}

private theorem zeroSystem (F : Set (Pol n)) : AffineZeroSet (zeros F) := by
  intro x hx
  change ¬ ∀ p ∈ F, eval x p = 0 at hx
  push Not at hx
  obtain ⟨p, hp, hn⟩ := hx
  exact ⟨p, hn, fun _ h => h p hp⟩

private theorem zeroPrime (P : Spec n) : ∃ F : Finset (Pol n), PrimeChart.locus P = zeros ↑F := by
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian P.asIdeal
  refine ⟨F, ?_⟩
  ext x
  change P.asIdeal ≤ RingHom.ker (eval x) ↔ (F : Set (Pol n)) ⊆ RingHom.ker (eval x)
  rw [← hF, Submodule.span_le]

variable {X : Type} [TopologicalSpace X] (M : ProjectiveModel X n)

def meeting (H U : Set X) : Set (Subvariety X) :=
  {Z ∈ maximalMembers (inside H) | ((Z : Set X) ∩ U).Nonempty}

theorem ncard_meeting_le {H U : Set X} {Y : Subvariety X} {j : Fin n} (hH : IsClosed H)
    (hY : H ⊆ (Y : Set X)) (hU : IsOpen U) (hu : ∀ x ∈ U, M.rep x j ≠ 0)
    (hy : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0) {S : Set (Vec n)} (hS : AffineZeroSet S)
    (he : ∀ x ∈ (Y : Set X), x ∈ U → (x ∈ H ↔ M.chart j x ∈ S)) :
    (meeting H U).ncard ≤ (components (PrimeChart.locus (M.chartPrime j Y hy) ∩ S)).ncard := by
  classical
  have hz (Z : Subvariety X) (h : Z ∈ meeting H U) : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0 := by
    obtain ⟨x, hx, hxu⟩ := h.2
    exact ⟨x, hx, hu x hxu⟩
  let f := fun Z => if h : Z ∈ meeting H U then M.chartPrime j Z (hz Z h) else M.chartPrime j Y hy
  refine ncard_le_ncard_of_injOn f ?_ ?_ (finite_components _)
  · intro Z hZ
    simp only [f, dif_pos hZ]
    exact M.chartPrime_component hH hY hU hu hS he hZ.1 hZ.2 hy _
  · intro Z hZ T hT h
    simp only [f, dif_pos hZ, dif_pos hT] at h
    exact le_antisymm ((M.chartPrime_le_iff _ _).mp h.ge) ((M.chartPrime_le_iff _ _).mp h.le)

theorem bound_meeting {U : Set X} (Y : Subvariety X) {j : Fin n}
    (hU : IsOpen U) (hu : ∀ x ∈ U, M.rep x j ≠ 0) (b : ℕ) :
    ∃ N, ∀ H : Set X, IsClosed H → H ⊆ (Y : Set X) →
      ∀ F : Set (Pol n), (∀ p ∈ F, p.totalDegree ≤ b) →
        (∀ x ∈ (Y : Set X), x ∈ U → (x ∈ H ↔ ∀ p ∈ F, eval (M.chart j x) p = 0)) →
        (meeting H U).ncard ≤ N := by
  classical
  by_cases hy : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0
  · obtain ⟨E, he⟩ := zeroPrime (M.chartPrime j Y hy)
    obtain ⟨N, hN⟩ := uniform_components n (max b (E.sup totalDegree))
    refine ⟨N, fun H hH hY F hF hf => ?_⟩
    have hc := M.ncard_meeting_le hH hY hU hu hy (zeroSystem F) hf
    have hset : PrimeChart.locus (M.chartPrime j Y hy) ∩ zeros F = zeros (↑E ∪ F) := by
      rw [he]
      ext x
      simp only [mem_inter_iff, zeros, mem_setOf_eq, mem_union, or_imp, forall_and]
    rw [hset] at hc
    refine hc.trans (hN _ ?_)
    rintro p (hp | hp)
    · exact (Finset.le_sup (f := totalDegree) hp).trans (le_max_right _ _)
    · exact (hF p hp).trans (le_max_left _ _)
  refine ⟨0, fun H _ hY _ _ _ => ?_⟩
  have he : meeting H U = ∅ := eq_empty_iff_forall_notMem.mpr (by
    rintro Z ⟨hZ, x, hx, hxu⟩
    exact hy ⟨x, hY (hZ.1 hx), hu x hxu⟩)
  simp [he]

end ZilberPink.Coordinates.ProjectiveModel
