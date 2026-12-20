import ZilberPink.MeridianOrbitSlide
import ZilberPink.ZEClass
import ZilberPink.ScottPlaces

/-! Preservation of actual positive peripheral classes, including the circle at infinity. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open RiemannCover.Inertia PathCover Hermitian Path.Homotopic.Quotient

variable {e : Change X Y} {a : X.G} {p p' : ℂ} {u : ℝ}

theorem map_circle (h : PeripheralLoop X.cover p u a) (he : ∀ t, e.map (around p u t) = around p' u t) :
    PeripheralLoop Y.cover p' u (e.loops a) := by
  obtain ⟨y,η,γ,hγ,ha⟩ := peripheralLoop_iff.mp h
  let ν : Path Y.w (e.restrict y) := (η.map e.restrict.continuous).cast e.restrict_center.symm rfl
  let δ := γ.map e.restrict.continuous
  refine peripheralLoop_iff.mpr ⟨_,ν,δ,fun t => ?_,?_⟩
  · change e.map (γ t).val = _
    rw [hγ,he]
  have he' : e.onPath ((η.trans γ).trans η.symm) = (ν.trans δ).trans ν.symm := by
    unfold Change.onPath
    rw [Path.map_trans,Path.map_trans,Path.cast_trans _ _ _ rfl _,Path.cast_trans _ _ _ rfl _]
    rfl
  change a = FundamentalGroup.fromPath (mk ((η.trans γ).trans η.symm)) at ha
  rw [ha,e.loops_apply,he']

theorem Slide.finite {p : ℂ} (he : Slide e) (hp : p ∈ X.P) (h : Meridian (some p) a) :
    Meridian (some (e.map p)) (e.loops a) := by
  obtain ⟨R,t,ht,hR,hU,ha⟩ := h
  obtain ⟨D,hD,hd⟩ := (EndAngle.finite_geometry p (ht.trans hR)).sheets_of_peripheral
    (punctured_rightDeck X.P X.w) hU ht (around_finite ht hR) ha
  obtain ⟨ε,hε,heq⟩ := Metric.mem_nhds_iff.mp (he.near p hp)
  let S := min R ε
  have hs : 0 < S := lt_min (ht.trans hR) hε
  obtain ⟨v,hv,hv'⟩ := exists_between hs
  have he' (z : ℂ) (hz : ‖z - p‖ < S) : e.map z = z + (e.map p - p) :=
    heq (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.trans_le (min_le_right _ _)))
  refine ⟨S,v,hv,hv',?_,?_⟩
  · intro z hz
    let w := z - (e.map p - p)
    have hw : w - p = z - e.map p := by unfold w;abel
    have hh : ‖w - p‖ < S := by rw [hw];exact hz.2
    have hx : w ∈ finiteEnd p R := ⟨by rw [hw];exact hz.1,hh.trans_le (min_le_left _ _)⟩
    rw [←e.image]
    exact ⟨w,hU hx,by rw [he' w hh];exact sub_add_cancel _ _⟩
  refine map_circle (hd ▸ hD.peripheral hv (around_finite hv (hv'.trans_le (min_le_left _ _)))) ?_
  intro z
  rw [he' _ (around_finite hv hv' z).2]
  unfold around
  abel

theorem Slide.infinity (he : Slide e) (h : Meridian none a) : Meridian none (e.loops a) := by
  obtain ⟨R,t,hR,ht,hU,ha⟩ := h
  obtain ⟨D,hD,hd⟩ := (EndAngle.infinity_geometry hR).sheets_of_peripheral
    (punctured_rightDeck X.P X.w) hU (hR.trans ht) (around_infinity hR ht) ha
  obtain ⟨M,hM⟩ := he.far
  let S := max R M
  have hs : 0 < S := hR.trans_le (le_max_left _ _)
  obtain ⟨v,hv⟩ := exists_gt S
  have he' (z : ℂ) (hz : z ∈ infinityEnd S) := hM z (lt_of_le_of_lt (le_max_right _ _) hz)
  refine ⟨S,v,hs,hv,?_,?_⟩
  · intro z hz
    rw [←e.image]
    exact ⟨z,hU (show R < ‖z‖ from lt_of_le_of_lt (le_max_left _ _) hz),he' z hz⟩
  exact map_circle (hd ▸ hD.peripheral (hs.trans hv) (around_infinity hR (lt_of_le_of_lt (le_max_left _ _) hv)))
    (fun z => he' _ (around_infinity hs hv z))

end
end ZilberPink.MeridianOrbit
