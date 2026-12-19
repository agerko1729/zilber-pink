import ZilberPink.QCDense
import ZilberPink.QCExtended
import ZilberPink.QJTrajectory

/-!
# Separated points in a projected holomorphic chart

An algebraic starting point and regular Jacobian entries
produce a rational trajectory. Density of the projected
chart over the algebraic numbers passes to that trajectory.
-/

namespace ZilberPink.Separation.Curve

open Filter
open scoped Topology

variable {d n m : ℕ} {g : Point d → Point n} {S T : Set (Point m)}

theorem RegularJacobian.closure_separatedOn (h : RegularJacobian g) (ha : AnalyticAt ℂ g 0)
    (hx : ∀ i, IsAlgebraic ℚ (g 0 i)) (e : Fin m → Fin n) (hd : DenseChart S (fun t => g t ∘ e))
    (hs : ∀ᶠ t in 𝓝 0, g t ∘ e ∈ S) (ht : ∀ᶠ t in 𝓝 0, g t ∘ e ∈ T) :
    (g 0 ∘ e) ∈ closure {y ∈ T | SeparatedOn S y} := by
  have hp : AnalyticAt ℂ (fun t => g t ∘ e) 0 :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp ha (e i)
  obtain ⟨s,_,_,_,_,he⟩ := exists_dense_arc hp hd (U := Set.univ) univ_mem
  obtain ⟨F,D,hr⟩ := h.exists_rational ha s
  let j := index d ∘ e
  have hj (z : ℂ) : extended g s z ∘ j = g (arc d s z) ∘ e := by
    rw [show j = index d ∘ e from rfl,← Function.comp_assoc,extended_index]
  have hu : Tendsto (arc d s) (𝓝 0) (𝓝 0) := by
    simpa only [arc_zero] using (analytic_arc d s 0).continuousAt.tendsto
  have hden : GermDense S (fun z => extended g s z ∘ j) := by
    simp only [hj]
    exact he
  have hh := hr.closure_separatedOn_of_dense (algebraic_extended hx s) j hden
    (by simpa only [hj] using hu.eventually hs)
    (T := T) (by simpa only [hj] using hu.eventually ht)
  simpa only [hj,arc_zero] using hh

/-- Every neighborhood in the chart contains a parameter
whose projected value is separated on the affine locus. -/
theorem RegularJacobian.exists_separatedOn (h : RegularJacobian g) (ha : AnalyticAt ℂ g 0)
    (hx : ∀ i, IsAlgebraic ℚ (g 0 i)) (e : Fin m → Fin n) (hd : DenseChart S (fun t => g t ∘ e))
    (hs : ∀ᶠ t in 𝓝 0, g t ∘ e ∈ S) {U : Set (Point d)} (hU : U ∈ 𝓝 0) :
    ∃ t ∈ U, SeparatedOn S (g t ∘ e) := by
  let T := (fun t => g t ∘ e) '' U
  have ht : ∀ᶠ t in 𝓝 0, g t ∘ e ∈ T := Filter.mem_of_superset hU (fun t ht => ⟨t,ht,rfl⟩)
  have he := h.closure_separatedOn ha hx e hd hs ht
  obtain ⟨_,_,⟨t,htu,rfl⟩,hy⟩ := mem_closure_iff_nhds.mp he Set.univ univ_mem
  exact ⟨t,htu,hy⟩

end ZilberPink.Separation.Curve
