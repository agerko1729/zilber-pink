import ZilberPink.FreeChartCoordinates

/-!
# Making designated coordinates free by an arbitrarily small change
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace FreeCoordinates

open Specialization MvPolynomial
local notation "K" => algebraicClosure ℚ ℂ
variable {h n : ℕ} (I : Finset (Fin h)) {p x y z : Vec h}

/-- Generic coordinates in a single fiber give a saturated arithmetic
locus. Only the selected coordinates are altered. -/
theorem frequently_saturated (x : Vec h) : ∃ᶠ y in 𝓝 x, Saturated I (fill I x y) := by
  classical
  let P := MvPolynomial (Fin h) K
  let f := fun (p : P) (y : Vec h) => value (fill I x y) p
  let S := {p : P // ∃ y, f p y ≠ 0}
  let U := fun p : S => {y | f p.val y ≠ 0}
  haveI : Countable P := GaugeDescent.countable_equations
  have ha (p : P) : AnalyticOnNhd ℂ (f p) univ := fun t _ =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (analytic_fill I x t)) p
  have ho (p : S) : IsOpen (U p) := isOpen_ne_fun (continuousOn_univ.mp (ha p.val).continuousOn) continuous_const
  have hd (p : S) : Dense (U p) := by
    intro t
    by_contra hn
    have hh : f p.val =ᶠ[𝓝 t] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with b hb
      exact not_not.mp (fun h => hb (subset_closure h))
    obtain ⟨w,hw⟩ := p.property
    exact hw ((ha p.val).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ t) hh (mem_univ w))
  intro hn
  obtain ⟨y,hy,h⟩ := mem_closure_iff_nhds.mp (dense_iInter_of_isOpen ho hd x) _ hn
  apply hy
  apply saturated_of_center
  intro z p hp
  rw [fill_twice]
  by_contra hbad
  exact mem_iInter.mp h ⟨p,z,hbad⟩ hp

end FreeCoordinates
end
end ZilberPink.Coordinates
