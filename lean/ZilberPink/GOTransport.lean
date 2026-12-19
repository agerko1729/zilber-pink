import ZilberPink.MTPullbackRanks
import ZilberPink.GenericMarking
import ZilberPink.Compactification

/-!
# Parallel transport under regular pullback

Path lifts on the two bases have the same changes of
marking. For a dominant map the generic groups coincide
in every reference marking.
-/

namespace ZilberPink.Coordinates

open Set Filter unitInterval
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}

namespace ProjectiveModel.RegularInCharts

variable (hf : N.RegularInCharts M f)

def onPoints : C(N.Points, M.Points) where
  toFun := M.point ∘ f ∘ N.value
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x U hU
    have hn : M.Near (f (N.value x)) (fun t => M.point t ∈ U) :=
      (M.eventually_point_iff _ _).mp hU
    exact (N.eventually_point_iff (N.value x) _).mpr (hf.preimage_near hn)

def onPath {x y : T} (γ : Path (N.point x) (N.point y)) : Path (M.point (f x)) (M.point (f y)) :=
  γ.map hf.onPoints.continuous

theorem imageClosure_whole [IrreducibleSpace X] [IrreducibleSpace T] (hd : DenseRange f) :
    hf.imageClosure (whole T) = whole X := by
  apply SetLike.coe_injective
  change closure (f '' univ) = univ
  rw [image_univ, hd.closure_range]

end ProjectiveModel.RegularInCharts

namespace Variation

variable (V : Variation M r) (hf : N.RegularInCharts M f) {x z : T}

theorem pullback_closedTransported (hv : V.ClosedTransported) : (V.pullback hf).ClosedTransported := by
  intro i x hx
  have he : (V.pullback hf).transported i ((V.pullback hf).markedGroup i x) =
      f ⁻¹' V.transported (f i) (V.markedGroup (f i) (f x)) := by
    ext t
    rw [mem_preimage, (V.pullback hf).mem_transported_iff ((V.pullback hf).covers t),
      V.mem_transported_iff (V.covers (f t))]
    rfl
  rw [he]
  exact (hv (f i) (f x) hx).preimage hf.continuous

theorem pullback_transportChange (γ : Path (N.point x) (N.point z)) :
    (V.pullback hf).transportChange γ = V.transportChange (hf.onPath γ) := by
  let W := V.pullback hf
  let δ := hf.onPath γ
  let K := fun t : I => (W.transportAlong γ t)⁻¹ * V.transportAlong δ t
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    filter_upwards [V.transportAlong_near δ t, W.transportAlong_near γ t] with u hv hw
    obtain ⟨hv, he⟩ := hv
    obtain ⟨hw, he'⟩ := hw
    let A := V.transition hv (V.covers _)
    change A * V.transportAlong δ u = V.transportAlong δ t at he
    change A * W.transportAlong γ u = W.transportAlong γ t at he'
    unfold K
    rw [← he, ← he', mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hh : (W.transportChange γ)⁻¹ * V.transportChange δ = 1 := by
    simpa only [K, transportAlong_zero, transportAlong_one, inv_mul_cancel] using
      hc.apply_eq_of_preconnectedSpace 1 0
  exact inv_mul_eq_one.mp hh

theorem pullback_monodromyGroup_le (z : T) :
    (V.pullback hf).monodromyGroup z ≤ V.monodromyGroup (f z) := by
  rintro _ ⟨γ, rfl⟩
  exact ⟨hf.onPath γ, (V.pullback_transportChange hf γ).symm⟩

theorem pullback_transportedFrame (γ : Path (N.point x) (N.point z)) :
    (V.pullback hf).transportedFrame γ = V.transportedFrame (hf.onPath γ) := by
  apply Subtype.ext
  exact congrArg (fun e : RationalChange r => e.l * V.H (f x) (f x)) (V.pullback_transportChange hf γ)

variable [IrreducibleSpace X] [IrreducibleSpace T]

theorem pullback_genericGroup (hs : M.Smooth) (ht : N.Smooth) (hd : DenseRange f) (z : T) :
    (V.pullback hf).genericGroup z = V.genericGroup (f z) := by
  letI := N.pathConnected_points
  let W := V.pullback hf
  obtain ⟨x, _, hx⟩ := (W.group_isGreatest (whole T)).1
  let γ := PathConnectedSpace.somePath (N.point x) (N.point z)
  have hm := (V.pullback_ranks hf hs (whole T)).1
  rw [hf.imageClosure_whole hd] at hm
  have hv : V.dimPointLie (f x) = V.data.g (whole X) := hx.trans hm
  rw [W.genericGroup_eq_transport ht hx γ, V.genericGroup_eq_transport hs hv (hf.onPath γ),
    V.pullback_transportChange hf γ]
  rfl

theorem pullback_chosenPeriodMap {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup (f z) ≤ Γ)
    (hΓ' : (V.pullback hf).monodromyGroup z ≤ Γ) (x : T) :
    (V.pullback hf).chosenPeriodMap hΓ' x = V.chosenPeriodMap hΓ (f x) := by
  letI := N.pathConnected_points
  let γ := PathConnectedSpace.somePath (N.point x) (N.point z)
  rw [(V.pullback hf).chosenPeriodMap_eq_class hΓ' γ, V.chosenPeriodMap_eq_class hΓ (hf.onPath γ),
    V.pullback_transportedFrame hf γ]
  rfl

end Variation
end ZilberPink.Coordinates
