import ZilberPink.ACOLocal
import ZilberPink.WeierstrassCoordinates

/-! A scalar vertical zero of finite order persists in nearby fibers. -/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

variable {d : ℕ}

open Weierstrass

theorem roots_near {f : Vec d × ℂ → ℂ} {x : Vec d} (hf : AnalyticAt ℂ f (x,0))
    (hx : f (x,0) = 0) (hn : ∃ᶠ z in 𝓝 (0:ℂ), f (x,z) ≠ 0)
    {P : Vec d × ℂ → Prop} (hp : ∀ᶠ u in 𝓝 (x,0), P u) :
    ∀ᶠ y in 𝓝 x, ∃ z, f (y,z) = 0 ∧ P (y,z) := by
  have hh : analyticOrderAt (fun z => f (x,0+z)) 0 ≠ ⊤ := by
    intro e
    apply hn
    filter_upwards [analyticOrderAt_eq_top.mp e] with z hz
    simpa using hz
  obtain ⟨m,c,hc,h₀,he⟩ := prepare_at hf hh
  have hm : m ≠ 0 := by
    have h := he.self_of_nhds.mp hx
    rintro rfl
    simp [monic,lower] at h
  filter_upwards [eventually_all_roots hc h₀ (he.and hp)] with y hy
  have hdeg := (monicPoly_degree (c y)).2.trans_ne hm
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (monicPoly (c y)) (Polynomial.degree_ne_of_natDegree_ne hdeg)
  have hz' : monic (c y) z = 0 := by simpa only [Polynomial.IsRoot.def,eval_monicPoly] using hz
  exact ⟨z,(hy z hz').1.mpr (by simpa using hz'),(hy z hz').2⟩

theorem projects_onto_open {f : Vec (d+1) → ℂ} {x : Vec (d+1)} (hf : AnalyticAt ℂ f x) (hx : f x = 0)
    {S : Set (Vec (d+1))} (hs : ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ S) :
    ∃ F : Vec (d+1) → Vec d, (∀ y, AnalyticAt ℂ F y) ∧ F '' S ∈ 𝓝 (0:Vec d) := by
  have aux : ∃ e : (Vec d × ℂ) ≃L[ℂ] Vec (d+1), ∀ᶠ y in 𝓝 (0:Vec d), ∃ z, x + e (y,z) ∈ S := by
    by_cases h : ∀ᶠ y in 𝓝 x, f y = 0
    · obtain ⟨e,_⟩ := coordinates_of_direction (show (1:Vec (d+1)) ≠ 0 from one_ne_zero)
      have ht : Tendsto (fun y => x + e (y,0)) (𝓝 0) (𝓝 x) := by
        simpa only [Prod.mk_zero_zero,map_zero,add_zero] using
          (show Continuous (fun y => x + e (y,0)) by fun_prop).tendsto 0
      exact ⟨e,(ht.eventually (hs.and h)).mono fun _ hy => ⟨0,hy.1 hy.2⟩⟩
    have hv : ∃ᶠ y in 𝓝 x, f y ≠ 0 := not_eventually.mp h
    obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
    obtain ⟨v,hv,hvr⟩ := (hv.and_eventually (Metric.ball_mem_nhds x hr)).exists
    obtain ⟨e,he⟩ := exists_finite_order_coordinates Metric.isOpen_ball (convex_ball _ _).isPreconnected hu ⟨v,hvr,hv⟩
    let g := fun u => x + e u
    have h₀ : g (0,0) = x := by simp [g]
    have hg : AnalyticAt ℂ g (0,0) := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
    have ht : Tendsto g (𝓝 (0,0)) (𝓝 x) := h₀ ▸ hg.continuousAt.tendsto
    have hz : ∃ᶠ z in 𝓝 (0:ℂ), f (g (0,z)) ≠ 0 := by
      apply not_eventually.mp
      exact fun hz => (he x (Metric.mem_ball_self hr)).ne (analyticOrderAt_eq_top.mpr hz)
    refine ⟨e,?_⟩
    filter_upwards [roots_near (hf.comp_of_eq hg h₀) (by simpa [h₀]) hz (ht.eventually hs)] with y hy
    obtain ⟨z,hz,hs⟩ := hy
    exact ⟨z,hs hz⟩
  obtain ⟨e,he⟩ := aux
  refine ⟨fun y => (e.symm (y-x)).1,fun y => ?_,?_⟩
  · exact analyticAt_fst.comp ((e.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  filter_upwards [he] with y hy
  obtain ⟨z,hz⟩ := hy
  exact ⟨x + e (y,z),hz,by simp⟩

end
end ZilberPink.Coordinates.ScalarIncidence
