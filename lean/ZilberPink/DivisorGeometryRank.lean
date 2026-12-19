import ZilberPink.DivisorGeometryRemovable

/-!
# Generic rank of extended holomorphic coordinates

An open set of interior parameters controls the maximal
rank throughout a connected parameter ball.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Module Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d k p : ℕ}
    {M : ProjectiveModel X n} {U : Set X} {ho : IsOpen U} {F : X → Vec k}

private theorem rank_frequently {f : Vec d → Vec k} {B : Set (Vec d)}
    (ho : IsOpen B) (hc : IsPreconnected B) (ha : AnalyticOnNhd ℂ f B)
    (he : ∃ t ∈ B, p ≤ finrank ℂ (fderiv ℂ f t).toLinearMap.range) {s : Vec d} (hs : s ∈ B) :
    ∃ᶠ t in 𝓝 s, p ≤ finrank ℂ (fderiv ℂ f t).toLinearMap.range := by
  have hd := (isOpen_dense_derivative_rank ho hc ha he).2
  intro hn
  have h₁ := mem_closure_iff_frequently.mp (hd ⟨s,hs⟩)
  obtain ⟨t,h,h'⟩ := (h₁.and_eventually ((continuous_subtype_val.tendsto ⟨s,hs⟩).eventually hn)).exists
  exact h' h

theorem LocalPlot.ranks_on_open {x : X} (A : M.LocalPlot univ x d) (ho : IsOpen U)
    (hn : U.Nonempty) (ha : M.GermAnalytic F x)
    (hr : M.Near x (fun y => ∀ h : y ∈ U, ∀ L : (M.restrictOpen ho).LocalPlot univ ⟨y,h⟩ d,
      (∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (F ∘ Subtype.val ∘ L.g) t).toLinearMap.range ≤ p) ∧
      (∃ᶠ t in 𝓝 0, p ≤ finrank ℂ (fderiv ℂ (F ∘ Subtype.val ∘ L.g) t).toLinearMap.range))) :
    (∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (F ∘ A.g) t).toLinearMap.range ≤ p) ∧
    (∃ᶠ t in 𝓝 0, p ≤ finrank ℂ (fderiv ℂ (F ∘ A.g) t).toLinearMap.range) := by
  let f := F ∘ A.g
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp ((A.center.symm ▸ ha).plot A.plot).eventually_analyticAt
  let B := Metric.ball (0 : Vec d) ε
  have ha : AnalyticOnNhd ℂ f B := fun _ h => hB h
  obtain ⟨y,hy,hr,h⟩ := M.exists_in_open_near ho hn (hr.and (A.near_recenter (Metric.ball_mem_nhds _ hε)))
  let a := A.q (M.chart A.j y)
  obtain ⟨hab,_,C,hC⟩ := h (mem_univ y)
  obtain ⟨L,hL⟩ := C.exists_restrictOpen (x := ⟨y,hy⟩) ho
  obtain ⟨hu,hl⟩ := hr hy L
  have he : F ∘ Subtype.val ∘ L.g =ᶠ[𝓝 0] fun s => f (a + s) := by
    rw [hC] at hL
    exact hL.mono fun _ h => congrArg F h
  have hd : ∀ᶠ t in 𝓝 (0 : Vec d), fderiv ℂ (F ∘ Subtype.val ∘ L.g) t = fderiv ℂ f (a + t) := by
    filter_upwards [he.eventually_nhds] with t ht
    rw [Filter.EventuallyEq.fderiv_eq ht,fderiv_comp_add_left]
  have hsub : Tendsto (fun t => t-a) (𝓝 a) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun t => t-a)).tendsto a
  have hu' : ∀ᶠ t in 𝓝 a, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ p := by
    filter_upwards [hsub.eventually (hu.and hd)] with t ht
    rw [ht.2,add_sub_cancel] at ht
    exact ht.1
  have hadd : Tendsto (fun t => a+t) (𝓝 0) (𝓝 a) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun t => a+t)).tendsto 0
  obtain ⟨t,hl,he,ht⟩ := (hl.and_eventually (hd.and (hadd.eventually (Metric.isOpen_ball.mem_nhds hab)))).exists
  rw [he] at hl
  refine ⟨?_,rank_frequently Metric.isOpen_ball (convex_ball _ _).isPreconnected ha ⟨_,ht,hl⟩ (Metric.mem_ball_self hε)⟩
  filter_upwards [Metric.ball_mem_nhds _ hε] with b hb
  by_contra! hhigh
  have hhi := rank_frequently Metric.isOpen_ball (convex_ball _ _).isPreconnected ha
    (p := p+1) ⟨b,hb,hhigh⟩ hab
  obtain ⟨t,ht,ht'⟩ := (hhi.and_eventually hu').exists
  omega

end ZilberPink.Coordinates.ProjectiveModel
