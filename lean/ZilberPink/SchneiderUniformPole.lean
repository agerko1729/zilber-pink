import ZilberPink.SchneiderPole
import ZilberPink.SchneiderPeriods

/-! Uniform bounds away from the poles and after clearing one nearby pole. -/

namespace ZilberPink.Schneider.Scaled

open Filter Set
open scoped Topology
noncomputable section

variable (D : Scaled)

theorem pole_add (x : ℂ) {a t : ℂ} (ha : a ∈ D.L.lattice) (ht : t ∈ D.L.lattice) :
    D.pole (a+t) (x+t) = D.pole a x := by
  by_cases he : x = a
  · rw [he,pole_self,pole_self]
  rw [D.pole_eq (D.L.lattice.add_mem ha ht) (fun h => he (add_right_cancel h)),
    D.pole_eq ha he,D.x_add x ht,add_sub_add_right_eq_sub]

theorem uniform_pole :
    ∃ C : ℝ, ∀ x, ‖D.xFn x‖ ≤ C ∨ ∃ a ∈ D.L.lattice, ‖x-a‖ ≤ 1 ∧ ‖D.pole a x‖ ≤ C := by
  let U := fun C : ℝ => {x : ℂ | ‖D.xFn x‖ ≤ C ∨ ∃ a ∈ D.L.lattice, ‖x-a‖ ≤ 1 ∧ ‖D.pole a x‖ ≤ C}
  have hU (x : ℂ) : ∃ C : ℝ, U C ∈ 𝓝 x := by
    by_cases hx : x ∈ D.L.lattice
    · refine ⟨‖D.pole x x‖+1,?_⟩
      filter_upwards [(D.pole_analytic x).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _),
        Metric.ball_mem_nhds x zero_lt_one] with t ht hu
      exact .inr ⟨x,hx,(by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hu).le),ht.le⟩
    refine ⟨‖D.xFn x‖+1,?_⟩
    filter_upwards [(D.x_analytic hx).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)] with t ht
    exact .inl ht.le
  choose C hC using hU
  obtain ⟨K,hK,hred⟩ := reduced D.L
  obtain ⟨T,_,hT⟩ := hK.elim_nhds_subcover (fun x => U (C x)) (fun x _ => hC x)
  obtain ⟨B,hB⟩ := (T.finite_toSet.image C).bddAbove
  refine ⟨B,fun x => ?_⟩
  obtain ⟨t,ht,hx⟩ := hred x
  obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp (hT hx)
  have hc : C z ≤ B := hB ⟨z,hz,rfl⟩
  rcases he with he|⟨a,ha,hd,he⟩
  · left
    rw [← sub_add_cancel x t,D.x_add _ ht]
    exact he.trans hc
  refine .inr ⟨a+t,D.L.lattice.add_mem ha ht,?_,?_⟩
  · rw [show x - (a+t) = x-t-a by ring]
    exact hd
  rw [← sub_add_cancel x t,D.pole_add _ ha ht]
  exact he.trans hc

end
end ZilberPink.Schneider.Scaled

namespace ZilberPink.Schneider.Curve

open Filter Set
open scoped Topology
noncomputable section

variable (D : Curve)

theorem pole_add (x : ℂ) {a t : ℂ} (ha : a ∈ D.L.lattice) (ht : t ∈ D.L.lattice) :
    D.pole (a+t) (x+t) = D.pole a x :=
  D.scaled.pole_add x ha ht

theorem uniform_pole :
    ∃ C : ℝ, ∀ x, ‖D.xFn x‖ ≤ C ∨ ∃ a ∈ D.L.lattice, ‖x-a‖ ≤ 1 ∧ ‖D.pole a x‖ ≤ C :=
  D.scaled.uniform_pole

end
end ZilberPink.Schneider.Curve
