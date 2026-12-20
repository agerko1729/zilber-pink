import ZilberPink.BraidTwistCircles
import ZilberPink.MeridianOrbitSlide

/-! A twist supported between the circles of radii three quarters and one. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

def rise (z : ℂ) := min 1 (max 0 (4*‖z‖-3))

def rotate (t : ℝ) (z : ℂ) := spin (t * rise z) * z

theorem rotate_continuous : Continuous (uncurry rotate) := by
  unfold uncurry rotate spin rise
  fun_prop

@[simp] theorem rotate_norm (t z) : ‖rotate t z‖ = ‖z‖ := by simp [rotate]

@[simp] theorem rotate_zero (z) : rotate 0 z = z := by simp [rotate]

theorem rotate_add (t s : ℝ) (z : ℂ) : rotate t (rotate s z) = rotate (t+s) z := by
  have he : rise (rotate s z) = rise z := by simp only [rise,rotate_norm]
  rw [rotate,he,rotate,rotate,add_mul,spin_add,mul_assoc]

def rotation (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun := rotate t
  invFun := rotate (-t)
  left_inv z := by rw [rotate_add,neg_add_cancel,rotate_zero]
  right_inv z := by rw [rotate_add,add_neg_cancel,rotate_zero]
  continuous_toFun := rotate_continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := rotate_continuous.comp (continuous_const.prodMk continuous_id)

theorem rotate_inner (t z) (hz : ‖z‖ ≤ 3/4) : rotate t z = z := by
  have he : rise z = 0 := by
    rw [rise,max_eq_left (by linarith only [hz] : 4*‖z‖-3 ≤ 0),min_eq_right zero_le_one]
  simp [rotate,he]

theorem rotate_outer (t z) (hz : 1 ≤ ‖z‖) : rotate t z = spin t * z := by
  have he : rise z = 1 := min_eq_left ((by linarith only [hz] : 1 ≤ 4*‖z‖-3).trans (le_max_right _ _))
  simp [rotate,he]

theorem twist_outer (z : ℂ) (hz : 1 ≤ ‖z‖) : rotation 1 z = z := by
  change rotate 1 z = z
  rw [rotate_outer _ _ hz,spin_one,one_mul]

theorem sites_norm (z : ℂ) (hz : z ∈ sites) : ‖z‖ < 3/4 ∨ 1 < ‖z‖ := by
  simp only [sites,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> norm_num

theorem twist_fixes (z) (hz : z ∈ sites) : rotation 1 z = z := by
  rcases sites_norm z hz with h|h
  · exact rotate_inner _ _ h.le
  exact twist_outer _ h.le

def changePlane : Change ⟨sites,base⟩ ⟨sites,base⟩ where
  map := rotation 1
  image := by
    change (rotation 1) '' (sites:Set ℂ)ᶜ = (sites:Set ℂ)ᶜ
    rw [image_compl_eq (rotation 1).bijective,show (rotation 1) '' (sites:Set ℂ) = sites from
      (image_congr twist_fixes).trans (image_id _)]
  center := twist_outer 1 (by simp)

theorem isSlide : MeridianOrbit.Slide changePlane := by
  refine ⟨fun z hz => ?_,1,fun z h => twist_outer _ h.le⟩
  have he : changePlane.map z = z := twist_fixes z hz
  rw [he,sub_self]
  rcases sites_norm z hz with h|h
  · filter_upwards [continuous_norm.continuousAt.tendsto.eventually (eventually_lt_nhds h)] with t ht
    rw [add_zero]
    exact rotate_inner _ _ ht.le
  filter_upwards [continuous_norm.continuousAt.tendsto.eventually (eventually_gt_nhds h)] with t ht
  rw [add_zero]
  exact twist_outer _ ht.le

theorem inner_off (t : ℝ) (z : Surface) (hz : ‖z.val‖ ≤ 1) : rotate t z.val ∉ sites := by
  intro h
  rcases sites_norm _ h with h'|h'
  · rw [rotate_norm] at h'
    rw [rotate_inner _ _ h'.le] at h
    exact z.property h
  rw [rotate_norm] at h'
  exact hz.not_gt h'

end
end ZilberPink.BraidTwist
