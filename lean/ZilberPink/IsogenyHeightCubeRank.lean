import ZilberPink.IsogenyHeightCubeCost
import ZilberPink.IsogenyHeightReduced

/-! # A pair of matched periods on the third elliptic power -/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors AffineLine ModelObj HodgeSum

abbrev cubic := origin.joint line standard 3

private def slot (i : Fin 3) := WeightedVariation.pullback (origin.slot_regular line 3 i) standard

def three := (slot 0).plus ((slot 1).plus (slot 2))

theorem cubic_eq : cubic = three := by
  change WeightedVariation.sum [slot 0,slot 1,slot 2] = _
  rw [WeightedVariation.sum,WeightedVariation.sum,WeightedVariation.sum_singleton]
  rfl

theorem triplePoint_rank {x y : Space twice} (h : PeriodMatch (coord x) (coord y)) :
    cubic.V.pointOrbitRank (triplePoint x y) + 2 ≤ cubic.V.data.a (whole cube.X) := by
  let v := external origin line (values axis) 3 (triplePoint x y)
  have hr (i : Fin 3 × Fin 1) : Related (periods v (0,0)) (periods v i) := by
    obtain ⟨i,j⟩ := i
    fin_cases i
    · exact Related.refl _
    · exact h
    exact Related.refl _
  have hp : parameterClasses v ⊆ {Set.univ} := by
    rintro _ ⟨i,_,rfl⟩
    apply Set.mem_singleton_iff.mpr
    exact Set.eq_univ_of_forall fun j => (hr i).symm.trans (hr j)
  have hh : (parameterClasses v).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hp (Set.finite_singleton _)
  rw [standard_power_domain,(standardParameters.power origin line 3).rank]
  change ↑(parameterClasses v).ncard + 2 ≤ (3:ℤ)
  omega

def tripleValues (x y : Space twice) : Unit ⊕ Unit ⊕ Unit → ℂ :=
  Sum.elim (fun _ => coord x) (Sum.elim (fun _ => coord y) (fun _ => coord x))

theorem tripleValues_avoids (x y : Space twice) : ∀ i, tripleValues x y i ∉ twice := by
  rintro (i|i|i) <;> apply coord_notMem

theorem reduced_triple : ∃ k : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ x y : Space twice,
    Cost (coord x) d → Cost (coord y) d → let z := triplePoint x y
    Reduced three.V.label (three.V.Q z) (three.V.H z z) (tripleValues x y) (d^k) := by
  obtain ⟨k,h⟩ := reduced_single
  refine ⟨k,fun {d} hd x y hx hy => ?_⟩
  have hh (t : Space twice) (ht : Cost (coord t) d) :
      Reduced standard.V.label (standard.V.Q t) (standard.V.H t t) (fun _ : Unit => coord t) (d^k) := by
    change Reduced UpperCharts.label UpperCharts.form
      (UpperCharts.splitting ((Patch.pick (coord t-0)).value (coord t-0))) _ _
    rw [sub_zero]
    exact h hd (coord_notMem t) ht
  exact (hh x hx).plus ((hh y hy).plus (hh x hx))

end
end ZilberPink.Legendre.IsogenyHeight
