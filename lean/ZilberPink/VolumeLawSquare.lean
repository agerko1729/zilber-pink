import ZilberPink.VolumeLawTests
import ZilberPink.VolumeGridStep
import ZilberPink.RectangleSubdivision

/-!
# The second moment of the constructed relative law equals the integrated gain
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b : X)

theorem U_step_upper {s t : ℝ} (h : s ≤ t) :
    V.U a b t - V.U a b s + 2*(t-s)*V.F a b s ≤ (t-s)^2 := by
  let f (u : ℝ) := V.U a b u + u*(2*V.F a b s) - (u-s)*(u-s)
  have hf (u : ℝ) : HasDerivAt f (-(2*V.F a b u) + 2*V.F a b s - 2*(u-s)) u := by
    have ht := (hasDerivAt_id u).sub_const s
    exact (((V.U_deriv a b u).add ((hasDerivAt_id u).mul_const (2*V.F a b s))).sub
      (ht.mul ht)).congr_deriv (by dsimp; ring)
  have hm : AntitoneOn f (Ici s) := antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun u _ => (hf u).continuousAt.continuousWithinAt)
    (fun u _ => (hf u).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hf u).deriv]; linarith only [V.F_diff a b (interior_subset hu)])
  have he := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  unfold f at he
  linarith only [he]

theorem secondAbove {x : ℝ} (hx : 0 ≤ x) :
    (V.law a b).secondAbove x = V.U a b x + V.U b a x := by
  let f (s : ℝ) := ((V.law a b).secondAbove s - V.U a b s - V.U b a s)/2
  have hh (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : |f s - f t| ≤ (t-s)^2 := by
    have hd := (V.law a b).secondAbove_step hs hst
    rw [V.firstAbove] at hd
    unfold f
    rw [abs_le]
    constructor
    · linarith only [hd.2,V.U_step a b hst,V.U_step b a hst,sq_nonneg (t-s)]
    · linarith only [hd.1,V.U_step_upper a b hst,V.U_step_upper b a hst]
  have hj (t : ℝ) (ht : x ≤ t) : f t = f x := by
    have h₁ := Law.monotone_threshold (f := f)
      (fun s u hs hu => by linarith only [(abs_le.mp (hh s u hs hu)).2]) x t hx ht
    have h₂ := Law.monotone_threshold (f := fun s => -f s)
      (fun s u hs hu => by linarith only [(abs_le.mp (hh s u hs hu)).1]) x t hx ht
    linarith only [h₁,h₂]
  have hs : Tendsto f atTop (𝓝 0) := by
    have hl := ((V.law a b).secondAbove_zero_limit.div_const 2)
    rw [zero_div] at hl
    refine hl.congr' ?_
    filter_upwards [V.U_large a b,V.U_large b a] with u hu hv
    simp [f,hu,hv]
  have he : f x = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun t ht => (hj t ht).symm)) hs
  unfold f at he
  linarith only [he]

theorem second : (V.law a b).second = V.E a b := by
  rw [← Law.secondAbove_zero,V.secondAbove a b le_rfl]
  rfl

end Volume

end
end ZilberPink.Transport
