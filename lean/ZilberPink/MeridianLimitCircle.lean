import ZilberPink.PhysicalIndexRadius

/-!
# The same based meridian on arbitrarily small circles

This uses the shrinking construction of PhysicalIndexRadius,
with arbitrary upper bound on the radius in the local coordinate.
-/

namespace ZilberPink.Fuchsian.MeridianLimit

open Set Coordinates PlaneVariation HodgeMinors Energy.Hermitian Energy.Hermitian.EndCover
open unitInterval RiemannCover RiemannCover.Inertia PathCover Physical
noncomputable section

variable {P : Finset ℂ} (q : Pole P)

theorem exists_circle_small {ε : ℝ} (hε : 0 < ε) {z : punctured P} {a : Loops z} (h : Meridian (place q) a) :
    ∃ r, PeripheralLoop (puncturedCover P z) (center q) r a ∧
      ‖q.u (around (center q) r 0)‖ ∈ Ioo 0 ε := by
  have hs := hε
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
    obtain ⟨u,hmax⟩ := exists_gt (max R ε⁻¹)
    have hu := lt_of_le_of_lt (le_max_left _ _) hmax
    refine ⟨u,he ▸ hD.peripheral (hR.trans hu) (around_infinity hR hu),?_⟩
    have hn := EndAngle.around_norm 0 (hR.trans hu) 0
    rw [sub_zero] at hn
    change ‖(around 0 u 0)⁻¹‖ ∈ _
    rw [norm_inv,hn]
    exact ⟨inv_pos.mpr (hR.trans hu),(inv_lt_comm₀ (hR.trans hu) hs).mpr
      (lt_of_le_of_lt (le_max_right _ _) hmax)⟩

def start : punctured {0} := ⟨1,by simp [punctured]⟩

def circle : Path start start where
  toFun t := ⟨Complex.exp (winding q * (t.val:ℂ)),by simp [punctured]⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp [start]
  target' := by
    apply Subtype.ext
    have h : Complex.exp (winding q) = 1 := by
      cases q <;> simp [winding,Complex.exp_neg,turn,Complex.exp_two_pi_mul_I]
    simpa [start] using h

theorem norm_circle (t : I) : ‖(circle q t).val‖ = 1 := by
  change ‖Complex.exp (winding q * (t.val:ℂ))‖ = 1
  have hw : (winding q).re = 0 := by cases q <;> simp [winding,turn,Complex.mul_re]
  simp [Complex.norm_exp,Complex.mul_re,hw]

theorem on_circle (r : ℝ) (t : I) :
    q.back (q.u (around (center q) r 0) * (circle q t).val) = around (center q) r t.val := by
  rw [show (circle q t).val = Complex.exp (winding q * (t.val:ℂ)) from rfl,← circle_winding,q.back_u]

end
end ZilberPink.Fuchsian.MeridianLimit
