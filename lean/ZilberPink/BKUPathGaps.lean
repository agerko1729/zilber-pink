import ZilberPink.BKUPathCost

/-!
# Crossing puncture-free intervals of logarithmic radii

An angular margin supplies holomorphic disks at every radius.
Between consecutive radii of punctures an exponential disk may
wrap around the center repeatedly.
-/

namespace ZilberPink.Coordinates.PunctureChain

open Filter Set Metric
open scoped Topology
noncomputable section

variable (D : Cost ℂ) (P : Finset ℂ) (s : ℝ)

/-- One holomorphic disk permits a bounded change in either direction. -/
def Cost.Disks : Prop := ∀ f : ℂ → ℂ, (∀ z ∈ ball 0 1, AnalyticAt ℂ f z ∧ f z ∉ P) →
  ∀ t : ℂ, ‖t‖ ≤ s → D.move (f 0) (f t) 2

variable {D P s}

theorem Cost.Disks.move (h : D.Disks P s) {R : ℝ} (hR : 0 < R) (f : ℂ → ℂ) {x y : ℂ}
    (hf : ∀ z ∈ ball x R, AnalyticAt ℂ f z ∧ f z ∉ P) (hy : ‖y-x‖ ≤ s*R) :
    D.move (f x) (f y) 2 := by
  let g := fun z : ℂ => x + (R:ℂ)*z
  have ha : ∀ z ∈ ball 0 1, AnalyticAt ℂ (f ∘ g) z ∧ (f ∘ g) z ∉ P := by
    intro z hz
    have hh : g z ∈ ball x R := by
      rw [mem_ball,dist_eq_norm,show g z-x = (R:ℂ)*z by simp [g],norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hR]
      exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hz)
    exact ⟨(hf _ hh).1.comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id)),(hf _ hh).2⟩
  have hb : ‖(y-x)/(R:ℂ)‖ ≤ s := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (div_le_iff₀ hR).mpr hy
  have hc : g ((y-x)/(R:ℂ)) = y := by
    have hr : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    unfold g
    field_simp
    ring
  simpa only [Function.comp_apply,hc,show g 0=x by simp [g]] using h (f ∘ g) ha _ hb

def ray (p w z : ℂ) : ℂ := p + Complex.exp z * w

private def radii (P : Finset ℂ) (p w : ℂ) : Finset ℝ := P.image (fun q => Real.log (‖q-p‖/‖w‖))

private theorem re_mem_of_ray {p w z : ℂ} (hw : w ≠ 0) (hz : ray p w z ∈ P) :
    z.re ∈ radii P p w := by
  refine Finset.mem_image.mpr ⟨_,hz,?_⟩
  rw [ray,add_sub_cancel_left,norm_mul,Complex.norm_exp,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw),
    Real.log_exp]

theorem Cost.Disks.ray (h : D.Disks P s) (hs : 0 < s) {η : ℝ} (hη : 0 < η) {N : ℕ}
    (hN : (2:ℝ) ≤ (1 + s*(min η 1)/2)^N) {p w : ℂ} (hw : w ≠ 0)
    (hangle : ∀ z : ℂ, |z.im| < η → PunctureChain.ray p w z ∉ P)
    {u v : ℝ} (huv : u ≤ v) :
    D.move (PunctureChain.ray p w u) (PunctureChain.ray p w v) ((2*(1+(v-u))^N)^(2 * 2^P.card)) := by
  let F := radii P p w
  let f := PunctureChain.ray p w
  let e := s*(min η 1)/2
  have he : 0 < e := by unfold e; positivity
  have he₁ : 2*e ≤ s*η := by
    unfold e
    linarith [mul_le_mul_of_nonneg_left (min_le_left η 1) hs.le]
  have he₂ : 2*e ≤ s := by
    unfold e
    linarith [mul_le_mul_of_nonneg_left (min_le_right η 1) hs.le]
  have ha (z : ℂ) : AnalyticAt ℂ f z :=
    analyticAt_const.add (analyticAt_cexp.mul analyticAt_const)
  have ht (a b : ℝ) (hab : a ≤ b) (hn : ∀ t ∈ F, t ∉ Ioo a b) :
      D.move (f a) (f b) ((2*(1+(b-a))^N)^2) := by
    refine D.interval (f := fun t => f t) he hN hab fun x hx y hy hxy => ?_
    let m := min (x-a) (b-x)
    have hdist : ‖(y:ℂ)-(x:ℂ)‖ ≤ e*(1+m) := by
      simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hxy
    by_cases hm : m ≤ 1
    · refine h.move hη f (fun z hz => ⟨ha z,hangle z ?_⟩) (hdist.trans ?_)
      · have h' := (Complex.abs_im_le_norm (z-x)).trans_lt (show ‖z-(x:ℂ)‖ < η by simpa only [mem_ball,dist_eq_norm] using hz)
        simpa using h'
      · exact (by nlinarith only [hm,he,he₁] : e*(1+m) ≤ s*η)
    · have hm' : 1 < m := lt_of_not_ge hm
      refine h.move (by linarith : 0 < m) f (fun z hz => ⟨ha z,fun hp => ?_⟩) (hdist.trans ?_)
      · apply hn _ (re_mem_of_ray hw hp)
        have h' := (Complex.abs_re_le_norm (z-x)).trans_lt (show ‖z-(x:ℂ)‖ < m by simpa only [mem_ball,dist_eq_norm] using hz)
        rw [Complex.sub_re,Complex.ofReal_re,abs_lt] at h'
        have hm₁ : m ≤ x-a := min_le_left _ _
        have hm₂ : m ≤ b-x := min_le_right _ _
        exact ⟨by linarith,by linarith⟩
      · nlinarith only [he,hm',he₂]
  have hK : 1 ≤ 2*(1+(v-u))^N :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
  apply D.mono (D.across (f := fun t => f t) F huv (one_le_pow₀ (n := 2) hK) (by
    intro a b ha hab hb hn
    apply D.mono (ht a b hab hn)
    gcongr))
  rw [← pow_mul]
  exact pow_le_pow_right₀ hK (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) Finset.card_image_le))

end
end ZilberPink.Coordinates.PunctureChain
