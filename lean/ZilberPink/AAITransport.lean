import ZilberPink.AAILift
import ZilberPink.AAIVariation

/-!
# Parallel transport on a marked sheet

In the central markings at the endpoints, the inclusion
can have different indices. In flat markings along the
path it is locally constant.
-/

namespace ZilberPink.Coordinates.DirectImage.Charts

open Set Function Filter
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n q r : ℕ}
    {M : ProjectiveModel X m} {N : ProjectiveModel Y n} {f : X → Y}
    {h : M.RegularInCharts N f}

variable (C : Charts h q) (V : Variation M r)

open unitInterval

theorem transport {x y : X} (γ : Path (M.point x) (M.point y)) :
    insertAt (r := r) (K := ℂ) (C.mark y) * (V.transportChange γ).l =
      ((C.push V).transportChange (h.onPath γ)).l * insertAt (r := r) (K := ℂ) (C.mark x) := by
  rw [← (C.push V).pullback_transportChange h γ]
  let W := (C.push V).pullback h
  let a := fun t : I => M.value (γ t)
  let K := fun t : I => ((W.transportAlong γ t)⁻¹).l * insertAt (r := r) (K := ℂ) (C.mark (a t)) * (V.transportAlong γ t).l
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    have ha : ∀ᶠ u in 𝓝 t, C.branch (f (a t)) (C.mark (a t)) (f (a u)) = a u :=
      γ.continuous.continuousAt.eventually
        ((M.eventually_point_iff (a t) (fun z =>
          C.branch (f (a t)) (C.mark (a t)) (f (M.value z)) = M.value z)).mpr (C.branch_near (a t)))
    filter_upwards [W.transportAlong_near γ t,V.transportAlong_near γ t,ha] with u hw hv he
    obtain ⟨hw, hw'⟩ := hw
    obtain ⟨hv, hv'⟩ := hv
    have hh : insertAt (r := r) (K := ℂ) (C.mark (a t)) * (V.transition hv (V.covers _)).l =
        (W.transition hw (W.covers _)).l * insertAt (r := r) (K := ℂ) (C.mark (a u)) := C.insert_change V he
    change W.transition hw _ * W.transportAlong γ u = W.transportAlong γ t at hw'
    change V.transition hv _ * V.transportAlong γ u = V.transportAlong γ t at hv'
    unfold K
    rw [← hw', ← hv', mul_inv_rev, RationalChange.mul_l, RationalChange.mul_l]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (insertAt (r := r) (K := ℂ) (C.mark (a t))), hh, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((W.transition hw _)⁻¹).l, ← RationalChange.mul_l,
      inv_mul_cancel, RationalChange.one_l, Matrix.one_mul]
  have h₀ (k : ℕ) : RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin k → ℤ)) = 1 := by
    apply RationalChange.eq_of_left_eq
    simp [RationalChange.ofLattice, LinearMap.toMatrix'_id]
  have he : (W.transportChange γ).v * insertAt (r := r) (K := ℂ) (C.mark y) * (V.transportChange γ).l = insertAt (r := r) (K := ℂ) (C.mark x) := by
    simpa only [K, a, Path.source, Path.target, ProjectiveModel.value_point, Variation.transportAlong_one,
      Variation.transportAlong_zero, h₀, inv_one, RationalChange.inv_l, RationalChange.one_l,
      show (1 : RationalChange (q*r)).v = 1 from rfl, Matrix.one_mul, Matrix.mul_one] using
      hc.apply_eq_of_preconnectedSpace 1 0
  change _ = (W.transportChange γ).l * insertAt (r := r) (K := ℂ) (C.mark x)
  rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (W.transportChange γ).lv, Matrix.one_mul]

end ZilberPink.Coordinates.DirectImage.Charts
