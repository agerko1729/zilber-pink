import ZilberPink.PeriodSymmetryGroup
import ZilberPink.CrossingRun
import ZilberPink.JointCuspScale
import ZilberPink.LiftWallLimit

/-!
# A radial return forces finite monodromy transverse to a wall
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open WeightEstimate DiskMetric JointCusp HalfplaneProduct JointCusp.Wall Energy.Hermitian.EndCover

variable {r d : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {T : RationalChange r} {H : ℂ → Mat r}

theorem WeightEstimate.Shift.order_of_return (h : Shift w a Q H T.l)
    (hQ : Γ ≤ PeriodSymmetry.isometries Q) (hI : ∀ e ∈ Γ, e.integral) (hT : T ∈ Γ)
    {b : PolarizedQuotient w a Q Γ} {u : ℝ → PolarizedQuotient w a Q Γ}
    (hu : Tendsto u atTop (𝓝 b))
    (he : ∀ y : ℝ, 0 < y → ∀ hB : Polarized w a Q (H ((y:ℂ)*Complex.I)),
      PolarizedQuotient.mk Γ ⟨_,hB.mem_polarizedFrames⟩ = u y) : IsOfFinOrder T := by
  obtain ⟨N,hN⟩ := finite_order_near hQ hI b (5/4)
  obtain ⟨c,hc,hbd⟩ := exists_height w a 1 N
  obtain ⟨y,hy,hb⟩ := ((eventually_gt_atTop c).and (hu.eventually hN)).exists
  let s := (y:ℂ)*Complex.I
  have hs : c < s.im := by simpa [s] using hy
  have hp := (h.horizontal s (hc.trans hs)).1
  apply isOfFinOrder_inv_iff.mp
  refine hb _ (Γ.inv_mem hT) _ hp (he y (hc.trans hy) hp) (fun m hm v hv => ?_)
  have hm' := Γ.pow_mem (Γ.inv_mem hT) m
  have hh : H s = (T⁻¹^m).l * H (s+m) := by
    rw [h.iterate m _ (hc.trans hs),← RationalChange.pow_l,← mul_assoc,← RationalChange.mul_l,
      inv_pow,inv_mul_cancel,RationalChange.one_l,one_mul]
  have htr : T⁻¹^m ∈ integralFlagTransports a Q Q (H (s+m)) (H s) := by
    refine ⟨hI _ hm',hQ hm',fun p => ?_⟩
    rw [hh]
    exact (columnSpace_mul ..).symm
  have hd := hbd Q H h.horizontal s hs m hm v hv
  simp only [mul_one,Complex.ofReal_natCast] at hd
  have hs' : 0 < (s+(m:ℂ)).im := by simpa using hc.trans hs
  exact (quadratic_weilForm_transport (h.horizontal _ hs').1 hp htr v).le.trans hd
end
end ZilberPink.Coordinates
