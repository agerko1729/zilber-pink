import ZilberPink.PlaneVariationAtlas
import ZilberPink.InertiaMeridian

/-!
# Logarithmic coordinates of arbitrarily small meridians

The positively oriented circle in the affine plane runs in
the opposite direction in the coordinate at infinity.
-/

namespace ZilberPink.Fuchsian.Physical

open Set Coordinates PlaneVariation HodgeMinors Energy.Hermitian Energy.Hermitian.EndCover
open unitInterval RiemannCover RiemannCover.Inertia PathCover
noncomputable section

variable {P : Finset ℂ} (q : Pole P)

def place : Place := q.map Subtype.val

def center : ℂ := q.elim 0 Subtype.val

theorem exists_circle {z : punctured P} {a : Loops z} (h : Meridian (place q) a) :
    ∃ r, PeripheralLoop (puncturedCover P z) (center q) r a ∧
      ‖q.u (around (center q) r 0)‖ ∈ Ioo 0 q.radius.r := by
  have hs := q.radius.pos
  cases q with
  | some p =>
    obtain ⟨R,r,hr,hr',hU,ha⟩ := h
    obtain ⟨D,hD,he⟩ := (EndAngle.finite_geometry p.val (hr.trans hr')).sheets_of_peripheral
      (punctured_rightDeck P z) hU hr (around_finite hr hr') ha
    obtain ⟨u,hu,hmin⟩ := exists_between (lt_min (hr.trans hr') hs)
    refine ⟨u,he ▸ hD.peripheral hu (around_finite hu (hmin.trans_le (min_le_left _ _))),?_⟩
    change ‖around p.val u 0 - p.val‖ ∈ _
    rw [EndAngle.around_norm _ hu]
    exact ⟨hu,hmin.trans_le (min_le_right _ _)⟩
  | none =>
    obtain ⟨R,r,hR,hr,hU,ha⟩ := h
    obtain ⟨D,hD,he⟩ := (EndAngle.infinity_geometry hR).sheets_of_peripheral
      (punctured_rightDeck P z) hU (hR.trans hr) (around_infinity hR hr) ha
    obtain ⟨u,hmax⟩ := exists_gt (max R (Pole.radius (none : Pole P)).r⁻¹)
    have hu := lt_of_le_of_lt (le_max_left _ _) hmax
    refine ⟨u,he ▸ hD.peripheral (hR.trans hu) (around_infinity hR hu),?_⟩
    have hn := EndAngle.around_norm 0 (hR.trans hu) 0
    rw [sub_zero] at hn
    change ‖(around 0 u 0)⁻¹‖ ∈ _
    rw [norm_inv,hn]
    exact ⟨inv_pos.mpr (hR.trans hu),(inv_lt_comm₀ (hR.trans hu) hs).mpr
      (lt_of_le_of_lt (le_max_right _ _) hmax)⟩

def winding : ℂ := q.elim (-turn) (fun _ => turn)

theorem circle_winding (r t : ℝ) :
    q.u (around (center q) r t) = q.u (around (center q) r 0) * Complex.exp (winding q * t) := by
  have he : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I = turn * t := by unfold turn; push_cast; ring
  rw [EndAngle.around_zero,around,he]
  cases q with
  | some p => simp [Pole.u,center,winding]
  | none => simp only [Pole.u,center,winding,Option.elim_none,zero_add,neg_mul,Complex.exp_neg,mul_inv_rev]; ring

theorem exists_angle {r : ℝ} (hr : ‖q.u (around (center q) r 0)‖ ∈ Ioo 0 q.radius.r) :
    ∃ z : I → ℂ, Continuous z ∧ (∀ t, ‖Complex.exp (z t)‖ ≤ 1) ∧
      (∀ t, q.back (powerDisk 0 q.radius.r 1 (Complex.exp (z t))) = around (center q) r t.val) ∧
      (z 1 = z 0 + turn ∨ z 0 = z 1 + turn) := by
  let v := q.param (around (center q) r 0)
  have hv : v ≠ 0 := div_ne_zero (norm_pos_iff.mp hr.1) q.scale_ne
  have hn : ‖v‖ < 1 := by rw [show v = _ / q.scale from rfl,norm_div,q.norm_scale,div_lt_one q.radius.pos]; exact hr.2
  let z := fun t : I => Complex.log v + winding q * (t.val:ℂ)
  have he (t : I) : Complex.exp (z t) = v * Complex.exp (winding q * (t.val:ℂ)) := by
    unfold z
    rw [Complex.exp_add,Complex.exp_log hv]
  refine ⟨z,by unfold z; fun_prop,?_,?_,?_⟩
  · intro t
    have hw : (winding q).re = 0 := by cases q <;> simp [winding,turn,Complex.mul_re]
    rw [he,norm_mul,Complex.norm_exp]
    simpa [Complex.mul_re,hw] using hn.le
  · intro t
    rw [he,show v * Complex.exp (winding q * ↑t.val) = q.param (around (center q) r t.val) by
      unfold v Pole.param; rw [circle_winding q r t.val]; ring,q.powerDisk_param,q.back_u]
  cases q <;> simp [z,winding]

end
end ZilberPink.Fuchsian.Physical
