import ZilberPink.AALSimpleLocus
import ZilberPink.ProjectiveConnected
import ZilberPink.ZLAmbient

/-!
# Excluding the missing part of an affine chart

For a stable model, a single finite list of equations
over the algebraic numbers detects the boundary in the
closure of the chart. This list works on every subvariety.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

open PrimeChart.ArithmeticProjection

theorem StableOverAlgebraics.chart_boundary [IrreducibleSpace X] (hM : M.StableOverAlgebraics)
    (hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0) :
    ∃ E : Finset (JetRing n), (∀ p ∈ E, Algebraic p) ∧
      ∀ w ∈ PrimeChart.locus (M.chartPrime j (whole X) hj),
        w ∈ M.affinePiece j (whole X) ↔ ∃ p ∈ E, eval w p ≠ 0 := by
  classical
  let P := M.chartPrime j (whole X) hj
  let T := M.affinePiece j (whole X)
  have hT : Invariant T := by
    rintro σ _ ⟨x,_,hx,rfl⟩
    exact ⟨hM.act σ x,mem_univ _,hM.chart_act σ hx⟩
  have hP (q : JetRing n) : q ∈ P.asIdeal ↔ ∀ w ∈ T, eval w q = 0 := by
    rw [M.mem_chartPrime]
    exact ⟨by rintro h _ ⟨x,hx,hj,rfl⟩; exact h x hx hj,fun h x hx hj => h _ ⟨x,hx,hj,rfl⟩⟩
  let D := PrimeChart.locus P \ T
  have hD : Invariant D := fun σ x hx => ⟨hT.locus hP σ x hx.1,hT.complement σ x hx.2⟩
  let A : Set (JetRing n) := {p | Algebraic p ∧ ∀ w ∈ D, eval w p = 0}
  obtain ⟨E,hE,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp
    (IsNoetherian.noetherian (Ideal.span A))
  refine ⟨E,fun p hp => (hE hp).1,fun w hw => ?_⟩
  constructor
  · rintro ⟨x,_,hx,rfl⟩
    obtain ⟨p,hp,ht⟩ := M.exists_affinePiece_equation_at j (whole X) hj x hx
    have hd : ∀ v ∈ D, eval v p = 0 := fun v hv => Classical.byContradiction (fun h => hv.2 (ht v hv.1 h))
    obtain ⟨q,hq,hq',hn⟩ := hD.separator hd hp
    by_contra! hz
    have hh : Ideal.span A ≤ RingHom.ker (eval (M.chart j x)) := by
      rw [show Ideal.span A = Ideal.span (E : Set (JetRing n)) from he, Ideal.span_le]
      exact hz
    exact hn (hh (Ideal.subset_span ⟨hq,hq'⟩))
  rintro ⟨p,hp,hn⟩
  by_contra h
  exact hn ((hE hp).2 w ⟨hw,h⟩)

theorem mem_of_chartIdeal {Y : Subvariety X} {x : X} (hj : M.rep x j ≠ 0)
    (h : ∀ p ∈ M.chartIdeal j (Y : Set X), eval (M.chart j x) p = 0) : x ∈ (Y : Set X) := by
  obtain ⟨E,hE,he⟩ := (M.closed_iff _).mp Y.isClosed
  rw [he]
  apply (M.cone_chart hj hE).mpr
  obtain ⟨F,hF⟩ := hE.1
  rw [hF]
  intro p hp
  apply h p
  apply (M.mem_chartIdeal _ _ _).mpr
  intro u hu hj'
  have ht := (M.cone_chart hj' hE).mp (he.subset hu)
  rw [hF] at ht
  exact ht p hp

end
end ZilberPink.Coordinates.ProjectiveModel
