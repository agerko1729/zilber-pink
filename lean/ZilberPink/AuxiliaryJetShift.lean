import ZilberPink.ABIProbe

/-!
# Translating the selected implicit coordinates

The free ambient directions remain unchanged when
the origin of the parameters moves.
-/

namespace ZilberPink.Precision.Locus.Chart

open Filter MvPolynomial Coordinates Separation
open scoped Topology

variable {n : ℕ} {s : Finset (Fin n)} {p : PolyField n} {x : Vec n} (C : Chart s p x)

theorem eventually_back : ∀ᶠ t in 𝓝 0, C.q (C.c t) = t := by
  have hc : Tendsto C.c (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have hq : Tendsto C.q (𝓝 x) (𝓝 0) := C.zero ▸ C.back.continuousAt.tendsto
  filter_upwards [C.equation,(hq.comp hc).eventually C.equation,hc.eventually C.recovers] with t he he' hr
  have h : values p (C.c t) - values p x ∈ free s := by
    rw [he,add_sub_cancel_left]
    exact (range_directions s _).mp ⟨t,rfl⟩
  rw [Function.comp_apply,hr h,he] at he'
  exact directions_injective s (add_left_cancel he'.symm)

theorem eventually_shift : ∀ᶠ t in 𝓝 0, ∃ A : Chart s p (C.c t), A.c = fun u => C.c (t + u) := by
  have hc : Tendsto C.c (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have hd : eval x (jac p).det ≠ 0 := by rw [RingHom.map_det]; exact C.det
  filter_upwards [hc.eventually ((jac p).det.continuous_eval.continuousAt.eventually_ne hd),
    C.analytic.eventually_analyticAt,hc.eventually C.back.eventually_analyticAt,C.eventually_back,
    C.equation.eventually_nhds,hc.eventually C.recovers.eventually_nhds] with t hd ha hb he hh hr
  rw [RingHom.map_det] at hd
  have hT : AnalyticAt ℂ (fun u : Vec (dimension s) => t + u) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun u : Vec (dimension s) => t + u) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using hT.continuousAt.tendsto
  refine ⟨⟨hd,fun u => C.c (t+u),fun y => C.q y - t,ha.comp_of_eq hT (add_zero t),
    congrArg C.c (add_zero t),hb.sub analyticAt_const,sub_eq_zero.mpr he,?_,?_⟩,rfl⟩
  · filter_upwards [ht.eventually hh] with u hu
    rw [hu,hh.self_of_nhds,map_add,add_assoc]
  have h : values p (C.c t) - values p x ∈ free s := by
    rw [hh.self_of_nhds,add_sub_cancel_left]
    exact (range_directions s _).mp ⟨t,rfl⟩
  filter_upwards [hr] with y hy hv
  have hv' := (free s).add_mem hv h
  rw [sub_add_sub_cancel] at hv'
  exact (congrArg C.c (add_sub_cancel t (C.q y))).trans (hy hv')

end ZilberPink.Precision.Locus.Chart
