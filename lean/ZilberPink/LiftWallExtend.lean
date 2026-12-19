import ZilberPink.LiftWallFrame

/-!
# Extension of a single flat marking across a coordinate hyperplane
-/

namespace ZilberPink.Coordinates

open Set Function Filter ComplexGerms WeightEstimate PuncturedLine HorizontalExtension
open scoped Matrix.Norms.Elementwise Topology
noncomputable section

variable {d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

namespace HorizontalExtension

private theorem generic_coordinate (x : Vec d) (i : Fin d) : ∀ᶠ t in generic x, t i ≠ 0 := by
  have hd : Dense {v : Vec d | v i ≠ 0} := by
    refine (dense_pi (univ : Set (Fin d)) (fun _ _ => dense_compl_singleton (0:ℂ))).mono ?_
    exact fun _ hv => hv i (mem_univ _)
  exact ⟨_,analyticAt_pi_iff.mp analyticAt_id i,mem_closure_iff_frequently.mp (hd x),.of_forall fun _ h => h⟩

theorem exists_wall_extension {U : Set (Vec d)} (ho : IsOpen U) (i : Fin d) {H : Vec d → Mat r}
    (h : ∀ x ∈ U, x i ≠ 0 → MarkedSource w a Q H x) :
    ∃ G : Vec d → Mat r, (∀ x, x i ≠ 0 → G x = H x) ∧
      ∀ x ∈ U, MarkedSource w a Q G x ∧ ContinuousAt (fun t => parts a (G t)) x := by
  classical
  have he (x) (hx : x ∈ U) : ∃ B : Mat r, Polarized w a Q B ∧
      Tendsto (fun t => parts a (H t)) (generic x) (𝓝 (parts a B)) := by
    apply exists_limit
    filter_upwards [generic_le_nhds (ho.mem_nhds hx),generic_coordinate x i] with t ht hi
    exact markedAt_iff.mpr (h t ht hi)
  let G := fun x => if hx : x ∈ U ∧ x i = 0 then (he x hx.1).choose else H x
  have hG (x) (hx : x i ≠ 0) : G x = H x := dif_neg fun h => hx h.2
  have ht (x) (hx : x ∈ U) : Polarized w a Q (G x) ∧
      Tendsto (fun t => parts a (H t)) (generic x) (𝓝 (parts a (G x))) := by
    by_cases hi : x i = 0
    · rw [show G x = _ from dif_pos (And.intro hx hi)]
      exact (he x hx).choose_spec
    have hh : ∀ᶠ y in 𝓝 x, MarkedAt w a Q H y := by
      filter_upwards [ho.mem_nhds hx,(continuous_apply i).continuousAt.eventually_ne hi] with y hy hi
      exact markedAt_iff.mpr (h y hy hi)
    rw [hG x hi]
    exact ⟨(h x hx hi).1,(continuousAt_parts hh).tendsto.mono_left generic_le_nhds⟩
  have hc (x) (hx : x ∈ U) : ContinuousAt (fun t => parts a (G t)) x := by
    intro S hS
    obtain ⟨B,hB,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hS
    have hnear := eventually_generic_near ((ht x hx).2.eventually hB)
    change ∀ᶠ y in 𝓝 x, parts a (G y) ∈ S
    filter_upwards [ho.mem_nhds hx,hnear] with y hy he
    exact hsub (hcl.mem_of_tendsto (ht y hy).2 he)
  have hg (x) (hx : x ∈ U) (hi : x i ≠ 0) : MarkedSource w a Q G x :=
    (h x hx hi).of_eventuallyEq (((continuous_apply i).continuousAt.eventually_ne hi).mono fun _ hy => (hG _ hy).symm)
  refine ⟨G,hG,fun x hx => ⟨?_,hc x hx⟩⟩
  by_cases hi : x i ≠ 0
  · exact hg x hx hi
  let v := fun t : Vec d => x+t
  have hv (t) : AnalyticAt ℂ v t := analyticAt_const.fun_add analyticAt_id
  have hu : ∀ᶠ t in 𝓝 0, v t ∈ U := (hv 0).continuousAt.eventually (ho.mem_nhds (by simpa [v] using hx))
  have hp : ∀ᶠ t in 𝓝 0, Polarized w a Q ((G ∘ v) t) := hu.mono fun _ h => (ht _ h).1
  have hc' : ∀ᶠ t in 𝓝 0, ContinuousAt (fun y => parts a ((G ∘ v) y)) t :=
    hu.mono fun t h => (hc _ h).comp (hv t).continuousAt
  have hm : ∀ᶠ t in generic 0, MarkedAt w a Q (G ∘ v) t := by
    filter_upwards [generic_le_nhds hu,generic_coordinate 0 i] with t ht h'
    have he : v t i ≠ 0 := by simpa [v,not_ne_iff.mp hi] using h'
    exact markedAt_iff.mpr ((hg _ ht he).comp (hv t))
  exact markedAt_iff.mp ⟨(ht x hx).1,frame_of_generic hm hp hc'⟩

end HorizontalExtension
end
end ZilberPink.Coordinates
