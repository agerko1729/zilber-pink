import ZilberPink.ACUTransverse
import ZilberPink.PeriodRank

/-!
# The flag rank at all branches of a logarithmic disk

In the coordinate on the logarithmic cover the entries of the
flag differential are functions of the disk parameter alone.
Their analytic continuation to the puncture makes the rank
constant on a sufficiently small punctured disk.
-/

namespace ZilberPink.Coordinates.Variation.LogDisk

open HodgeMinors PuncturedLine Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    (D : V.LogDisk p r f x T) {H : ℂ → Mat d}

def moving (t z : ℂ) (s : Vec 1) := phase D.N z * D.rotated t s

theorem moving_zero (t z : ℂ) : D.moving t z 0 = D.frame t z := by
  simp only [moving,rotated_zero,frame]

def lowering (t : ℂ) (ij : lowerEntries V.label) := D.logTangent t ij.val.1 ij.val.2

theorem analytic_lowering : AnalyticAt ℂ D.lowering 0 :=
  analyticAt_pi_iff.mpr fun ij => analyticAt_pi_iff.mp
    (analyticAt_pi_iff.mp D.analytic_logTangent ij.val.1) ij.val.2

theorem derivative_moving (t z : ℂ) (h : HorizontalFrame V.label (D.rotated t) (D.rotated t)) :
    flagDerivative V.label (D.moving t z) 1 = D.lowering t := by
  have ht : tangent (D.moving t z) 1 = phase D.N z * tangent (D.rotated t) 1 := by
    have he : tangent (fun _ : Vec 1 => phase D.N z) 1 = 0 := by ext; simp [tangent]
    unfold moving
    rw [tangent_mul_frame (A := fun _ => phase D.N z) (fun _ _ => analyticAt_const) h.analytic,
      he,zero_mul,add_zero]
  have he : (D.moving t z 0)⁻¹ * tangent (D.moving t z) 1 = D.logTangent t := by
    rw [ht,moving_zero,frame,Matrix.mul_inv_rev,mul_assoc,← mul_assoc (phase D.N z)⁻¹,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (phase_det D.N z)),one_mul]
    rfl
  exact funext fun ij => congrArg (fun A : Mat d => A ij.val.1 ij.val.2) he

variable {D}

theorem Lift.horizontal_moving (h : D.Lift H) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
      HorizontalFrame V.label (H ∘ center z) (D.moving t z) := by
  have hb := (eventually_nhdsWithin_iff.mp h.branches).eventually_nhds
  filter_upwards [h.horizontal_rotated,hb.filter_mono nhdsWithin_le_nhds] with t ht hb z hz
  refine ht.of_change _ (phase_det D.N z) ?_
  have hf : Tendsto (fun s : Vec 1 => Complex.exp (turn * center z s)) (𝓝 0) (𝓝 t) := by
    simpa only [center_zero,hz] using
      (show ContinuousAt (fun s : Vec 1 => Complex.exp (turn * center z s)) 0 from
        ((analyticAt_const.mul (analytic_center z)).cexp).continuousAt).tendsto
  filter_upwards [hf.eventually hb] with s hs l
  have he := hs (Complex.exp_ne_zero _) (center z s) rfl l
  change step V.label (D.frame (Complex.exp (turn*(z+s 0))) (z+s 0)) l = _ at he
  rw [D.frame_add t z s hz] at he
  exact (columnSpace_mul ..).symm.trans he

private theorem rank_one_or_zero {a : Fin d → ℤ} {B : Vec 1 → Mat d} :
    (flagDerivative a B 1 = 0 → flagRank a B = 0) ∧
    (flagDerivative a B 1 ≠ 0 → flagRank a B = 1) := by
  have he : flagRank a B = 0 ↔ flagDerivative a B = 0 := by
    rw [flagRank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
  constructor
  · intro h
    apply he.mpr
    apply LinearMap.ext
    intro v
    have hv : v = v 0 • (1 : Vec 1) := by ext i; simp [Fin.eq_zero i]
    rw [hv,map_smul,h,smul_zero,LinearMap.zero_apply]
  intro h
  have hn : flagRank a B ≠ 0 := fun hz => h (by rw [he.mp hz,LinearMap.zero_apply])
  have hl : flagRank a B ≤ 1 := by
    simpa only [flagRank,Vec,Module.finrank_pi,Fintype.card_fin] using (flagDerivative a B).finrank_range_le
  omega

theorem Lift.rank_dichotomy (h : D.Lift H) :
    (∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, flagRank V.label (D.moving t z) = 0) ∨
    (∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, flagRank V.label (D.moving t z) = 1) := by
  rcases D.analytic_lowering.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · left
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds,h.horizontal_rotated] with t ht hr z
    exact rank_one_or_zero.1 ((D.derivative_moving t z hr).trans ht)
  right
  filter_upwards [hn,h.horizontal_rotated] with t ht hr z
  exact rank_one_or_zero.2 (by rwa [D.derivative_moving t z hr])

end
end ZilberPink.Coordinates.Variation.LogDisk
