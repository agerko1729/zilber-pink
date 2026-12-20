import ZilberPink.ModularValuationHecke
import ZilberPink.IsogenyHeightIndex
import ZilberPink.LegendreDeltaIntegral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Polynomial.Lifts

/-! A modular correspondence preserves membership in every integrally closed subring of the complex numbers. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Polynomial
variable (V : Subring ℂ) [IsIntegrallyClosedIn V ℂ] {x y z : ℂ} {N : ℕ}

theorem mem_of_integral (h : IsIntegral ℤ x) : x ∈ V :=
  Subring.isIntegrallyClosedIn_iff.mp inferInstance h.tower_top

theorem mem_of_exceptional (h : x ∈ exceptional) : jInvariant x ∈ V :=
  mem_of_integral V (exceptional_integral_j h)

theorem mem_of_correspondence (hN : 0 < N) (h : Correspondence N x y) (hx : x ∈ V) : y ∈ V := by
  obtain ⟨w,hw,rfl,A,hA,rfl⟩ := h
  have hJ : Delta.J w ∈ V := by simpa using V.sub_mem hx (natCast_mem V 768)
  have hl : equation N w ∈ lifts (algebraMap V ℂ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro k
    obtain ⟨p,hp⟩ := polynomial_coeff hN k
    have hu : aeval (Delta.J w) p ∈ V := by
      rw [aeval_def,eval₂_eq_sum_range]
      exact V.sum_mem fun i _ => V.mul_mem (mem_of_integral V (p.coeff i).property) (V.pow_mem hJ i)
    exact ⟨⟨_,hu⟩,hp w hw⟩
  obtain ⟨p,hp,_,hm⟩ := lifts_and_degree_eq_and_monic hl (monic_equation N w)
  apply V.add_mem _ (natCast_mem V 768)
  apply Subring.isIntegrallyClosedIn_iff.mp inferInstance
  refine ⟨p,hm,?_⟩
  rw [←eval_map,hp,eval_equation,Node.product_vanishes hN hw A hA]

theorem correspondence_iff (hN : 0 < N) (h : Correspondence N x y) : x ∈ V ↔ y ∈ V :=
  ⟨mem_of_correspondence V hN h,mem_of_correspondence V hN (Node.correspondence_symm hN h)⟩

theorem periodMatch_iff (hx : x ∉ twice) (hy : y ∉ twice) (h : PeriodMatch x y) :
    jInvariant x ∈ V ↔ jInvariant y ∈ V := by
  obtain ⟨N,hN,he⟩ := (IsogenyHeight.periodMatch_iff_correspondence hx hy).mp h
  exact correspondence_iff V hN he

end
end ZilberPink.Legendre.ModularValuation
