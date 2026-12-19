import ZilberPink.YDDisk
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifts of Euclidean disks to a covering

Radial projection gives a global continuous extension of
each section. Sections meeting at one point agree on the
whole lens because it is convex.
-/

namespace ZilberPink.Energy

open Filter Set Metric
open scoped Topology

noncomputable section

namespace Disk

def clip (D : Disk) (z : ℂ) : ℂ :=
  D.center + (D.radius / max D.radius (dist z D.center)) • (z - D.center)

theorem continuous_clip (D : Disk) : Continuous D.clip := by
  have hn (z : ℂ) : max D.radius (dist z D.center) ≠ 0 := (D.pos.trans_le (le_max_left ..)).ne'
  exact continuous_const.add ((continuous_const.div (continuous_const.max
    (continuous_id.dist continuous_const)) hn).smul (continuous_id.sub continuous_const))

theorem clip_eq {D : Disk} {z : ℂ} (hz : z ∈ D.region) : D.clip z = z := by
  change dist z D.center ≤ D.radius at hz
  simp [clip,max_eq_left hz,D.pos.ne']

theorem clip_mem (D : Disk) (z : ℂ) : D.clip z ∈ D.region := by
  by_cases h : z ∈ D.region
  · rwa [clip_eq h]
  have hz : D.radius < dist z D.center := lt_of_not_ge h
  have hp : 0 < dist z D.center := D.pos.trans hz
  change dist (D.clip z) D.center ≤ D.radius
  rw [clip,max_eq_right hz.le,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos D.pos hp),← dist_eq_norm,div_mul_cancel₀ _ hp.ne']

end Disk

variable {Ω : Type*} [TopologicalSpace Ω] {U : Set ℂ} {π : Ω → U}

structure DiskLift (π : Ω → U) (D : Disk) where
  lift : ℂ → Ω
  cont : Continuous lift
  proj : ∀ z ∈ D.region, (π (lift z)).val = z

theorem exists_diskLift (hc : IsCoveringMap π) {D : Disk} (hD : D.region ⊆ U)
    {p : Ω} (hp : (π p).val = D.center) : ∃ L : DiskLift π D, L.lift D.center = p := by
  let j : C(ℂ,U) := ⟨fun z => ⟨D.clip z,hD (D.clip_mem z)⟩,D.continuous_clip.subtype_mk _⟩
  have hj : π p = j D.center :=
    Subtype.ext (hp.trans (Disk.clip_eq (D := D) (mem_closedBall_self D.pos.le)).symm)
  obtain ⟨L,⟨h₀,hL⟩,_⟩ := hc.existsUnique_continuousMap_lifts j D.center p hj
  refine ⟨⟨L,L.continuous,fun z hz => ?_⟩,h₀⟩
  exact (congrArg Subtype.val (congrFun hL z)).trans (Disk.clip_eq hz)

namespace DiskLift

variable {D E : Disk} (L : DiskLift π D) (M : DiskLift π E)

def region : Set Ω := L.lift '' D.region

theorem compact : IsCompact L.region := D.compact.image L.cont

theorem agree (hc : IsCoveringMap π) {z : ℂ} (hz : z ∈ D.region ∩ E.region)
    (he : L.lift z = M.lift z) : EqOn L.lift M.lift (D.region ∩ E.region) := by
  have hi : IsPreconnected (D.region ∩ E.region) :=
    ((convex_closedBall _ _).inter (convex_closedBall _ _)).isPreconnected
  exact hc.eqOn_of_comp_eqOn hi L.cont.continuousOn M.cont.continuousOn
    (fun _ h => Subtype.ext ((L.proj _ h.1).trans (M.proj _ h.2).symm)) hz he

theorem along (hc : IsCoveringMap π) {s t : ℝ} (hst : s ≤ t) {γ : ℝ → Ω}
    (hγ : ContinuousOn γ (Icc s t)) (hD : ∀ u ∈ Icc s t, (π (γ u)).val ∈ D.region)
    (h₀ : L.lift (π (γ s)).val = γ s) :
    ∀ u ∈ Icc s t, L.lift (π (γ u)).val = γ u := by
  have h : ContinuousOn (fun u => L.lift (π (γ u)).val) (Icc s t) :=
    (L.cont.comp (continuous_subtype_val.comp hc.continuous)).comp_continuousOn hγ
  exact hc.eqOn_of_comp_eqOn isPreconnected_Icc h hγ
    (fun _ hu => Subtype.ext (L.proj _ (hD _ hu))) (left_mem_Icc.mpr hst) h₀

end DiskLift
end
end ZilberPink.Energy
