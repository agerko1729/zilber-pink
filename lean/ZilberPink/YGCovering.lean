import ZilberPink.YGAtlas

/-!
# Planar charts on a covering of an open set

The covering may have infinitely many sheets. Its projection
serves as the coordinate on each lifted open disk.
-/

namespace ZilberPink.Energy

open Set Filter Metric
open scoped Topology

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] {U : Set ℂ} {π : Ω → U} {D : Disk}

def DiskLift.chart (L : DiskLift π D) (hc : IsCoveringMap π) :
    PlaneChart (fun y => (π y).val) where
  domain := ball D.center D.radius
  lift := L.lift
  cont := L.cont
  proj := fun _ hz => L.proj _ (ball_subset_closedBall hz)
  open_domain := isOpen_ball
  open_image := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z,hz,rfl⟩
    have hp : Continuous (fun y => (π y).val) := continuous_subtype_val.comp hc.continuous
    obtain ⟨V,hV,hmem,hi⟩ := hc.isLocalHomeomorph.isLocallyInjective (L.lift z)
    have he := L.proj z (ball_subset_closedBall hz)
    have hd : (π (L.lift z)).val ∈ ball D.center D.radius := by rwa [he]
    have hh : L.lift (π (L.lift z)).val ∈ V := by rwa [he]
    filter_upwards [hp.continuousAt (isOpen_ball.mem_nhds hd),hV.mem_nhds hmem,
      (L.cont.comp hp).continuousAt (hV.mem_nhds hh)] with x hx hx' hy
    exact ⟨(π x).val,hx,hi hy hx' (Subtype.ext (L.proj _ (ball_subset_closedBall hx)))⟩

theorem exists_planeChart (hU : IsOpen U) (hc : IsCoveringMap π) (x : Ω) :
    ∃ T : PlaneChart (fun y => (π y).val), x ∈ T.region := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (π x).property)
  let D : Disk := ⟨(π x).val,r/2,half_pos hr⟩
  have hD : D.region ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hs
  obtain ⟨L,hL⟩ := exists_diskLift hc hD (p := x) rfl
  exact ⟨L.chart hc,D.center,mem_ball_self D.pos,hL⟩

def PlaneAtlas.ofCovering (hU : IsOpen U) (hc : IsCoveringMap π) : PlaneAtlas Ω where
  proj := fun x => (π x).val
  cont := continuous_subtype_val.comp hc.continuous
  chart := fun x => (exists_planeChart hU hc x).choose
  mem := fun x => (exists_planeChart hU hc x).choose_spec

end
end ZilberPink.Energy
