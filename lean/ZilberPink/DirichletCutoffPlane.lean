import ZilberPink.YGFactors
import ZilberPink.DirichletCutoffs
import ZilberPink.MotionCuspRadial

/-!
# Smooth cutoffs of vanishing energy on any finitely punctured plane
-/

/-!
## Dirichlet energy of products of smooth cutoffs
-/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter
open MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LogCutoff

def rate (f : ℂ → ℝ) (z : ℂ) := ‖fderiv ℝ f z‖^2

structure Cost (f : ℂ → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounded : ∀ z, f z ∈ Icc 0 1
  integrable : Integrable (rate f)
  upper : (∫ z, rate f z) ≤ C

theorem of_bound {f v : ℂ → ℝ} {C : ℝ} (hs : ContDiff ℝ ∞ f)
    (hb : ∀ z, f z ∈ Icc 0 1) (hi : Integrable v) (hm : ∀ z, rate f z ≤ v z)
    (hu : (∫ z, v z) ≤ C) : Cost f C := by
  have hh : Integrable (rate f) := hi.mono' (((hs.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
    (.of_forall fun z => by rw [Real.norm_of_nonneg (show 0 ≤ rate f z from sq_nonneg _)]; exact hm z)
  exact ⟨hs,hb,hh,(integral_mono hh hi hm).trans hu⟩

variable {f g : ℂ → ℝ} {C D : ℝ}

theorem Cost.complement (h : Cost f C) : Cost (fun z => 1-f z) C := by
  refine of_bound (contDiff_const.sub h.smooth)
    (fun z => ⟨sub_nonneg.mpr (h.bounded z).2,sub_le_self _ (h.bounded z).1⟩) h.integrable ?_ h.upper
  intro z
  rw [rate,rate,((h.smooth.differentiable (by simp) z).hasFDerivAt.const_sub 1).fderiv,norm_neg]

theorem Cost.translate (h : Cost f C) (p : ℂ) : Cost (fun z => f (z-p)) C := by
  refine of_bound (h.smooth.comp (contDiff_id.sub contDiff_const)) (fun _ => h.bounded _)
    (h.integrable.comp_add_right (-p)) ?_ ?_
  · intro z
    rw [rate,rate,fderiv_comp_sub,← sub_eq_add_neg]
  rw [integral_add_right_eq_self]
  exact h.upper

theorem Cost.mul (hf : Cost f C) (hg : Cost g D) :
    Cost (fun z => f z*g z) (2*(C+D)) := by
  let h := fun z => f z*g z
  have hc : ContDiff ℝ ∞ h := hf.smooth.mul hg.smooth
  have hb (z) : h z ∈ Icc 0 1 := ⟨mul_nonneg (hf.bounded z).1 (hg.bounded z).1,
    mul_le_one₀ (hf.bounded z).2 (hg.bounded z).1 (hg.bounded z).2⟩
  have hle (z) : ‖fderiv ℝ h z‖ ≤ ‖fderiv ℝ f z‖ + ‖fderiv ℝ g z‖ := by
    have hd : fderiv ℝ h z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
      ((hf.smooth.differentiable (by simp) z).hasFDerivAt.mul (hg.smooth.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [hd,add_comm ‖fderiv ℝ f z‖]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (hf.bounded z).1,Real.norm_of_nonneg (hg.bounded z).1]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hf.bounded z).2)
      (mul_le_of_le_one_left (norm_nonneg _) (hg.bounded z).2)
  refine of_bound hc hb ((hf.integrable.add hg.integrable).const_mul 2) (fun z => ?_) ?_
  · simp only [Pi.add_apply,rate]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hle z) 2).trans ?_
    nlinarith only [sq_nonneg (‖fderiv ℝ f z‖-‖fderiv ℝ g z‖)]
  rw [integral_const_mul,integral_add' hf.integrable hg.integrable]
  linarith only [hf.upper,hg.upper]

end LogCutoff

end
end ZilberPink.Energy.Dirichlet

/-!
## A logarithmic step about a plane puncture
-/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter
open MeasureTheory
open scoped Topology ContDiff
noncomputable section

open Metric Cutoff
namespace LogCutoff

def step (a b : ℝ) (z : ℂ) := if z = 0 then 0 else profile a b (Real.log ‖z‖)

variable {a b : ℝ} (h : a < b) {z : ℂ}

theorem bounds (a b : ℝ) (z : ℂ) : step a b z ∈ Icc 0 1 := by
  unfold step
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact profile_mem _ _ _

theorem regular (a b : ℝ) (hz : z ≠ 0) :
    step a b =ᶠ[𝓝 z] profile a b ∘ Real.log ∘ norm :=
  (eventually_ne_nhds hz).mono fun _ hw => if_neg hw

include h

theorem inner (hz : ‖z‖ < Real.exp a) : step a b =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(continuous_norm.tendsto z).eventually (eventually_lt_nhds hz)] with w hw
  by_cases he : w = 0
  · exact if_pos he
  rw [step,if_neg he]
  exact profile_zero h ((Real.log_le_iff_le_exp (norm_pos_iff.mpr he)).mpr hw.le)

theorem outer (hz : Real.exp b < ‖z‖) : step a b =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [(continuous_norm.tendsto z).eventually (eventually_gt_nhds hz)] with w hw
  have he := (Real.exp_pos _).trans hw
  rw [step,if_neg (norm_pos_iff.mp he)]
  exact profile_one h ((Real.le_log_iff_exp_le he).mpr hw.le)

theorem smooth : ContDiff ℝ ∞ (step a b) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (inner h (by rw [hz,norm_zero]; exact Real.exp_pos _))
  exact ((smooth_profile a b).contDiffAt.comp z ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz))).congr_of_eventuallyEq
    (regular _ _ hz)

theorem derivative (hz : z ≠ 0) :
    ‖fderiv ℝ (step a b) z‖ = deriv (profile a b) (Real.log ‖z‖) / ‖z‖ := by
  have hd : DifferentiableAt ℝ norm z := (contDiffAt_norm ℝ hz).differentiableAt one_ne_zero
  have hl := (Real.hasDerivAt_log (norm_ne_zero_iff.mpr hz)).comp_hasFDerivAt z hd.hasFDerivAt
  have ht := ((smooth_profile a b).differentiable (by simp) (Real.log ‖z‖)).hasDerivAt.comp_hasFDerivAt z hl
  rw [(regular a b hz).fderiv_eq,ht.fderiv,norm_smul,norm_smul,norm_fderiv_norm hd,
    Real.norm_of_nonneg (deriv_profile_nn h _),Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_one,div_eq_mul_inv]

omit h in
theorem exists_constant :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a b : ℝ, a < b → ∀ t, deriv (profile a b) t ≤ D/(b-a) := by
  have hc := (smooth_profile 0 1).continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hc.continuousOn
  have hh (t : ℝ) : deriv (profile 0 1) t ≤ max 0 C := by
    by_cases h : t ∈ Icc 0 1
    · exact (hC ⟨t,h,rfl⟩).trans (le_max_right _ _)
    rw [deriv_profile_zero zero_lt_one h]
    exact le_max_left _ _
  refine ⟨max 0 C,le_max_left _ _,fun a b hab t => ?_⟩
  have he : profile a b = profile 0 1 ∘ fun y => (y-a)/(b-a) := by funext y; simp [profile]
  have hd := ((smooth_profile 0 1).differentiable (by simp) ((t-a)/(b-a))).hasDerivAt.comp t
    (((hasDerivAt_id' t).sub_const a).div_const (b-a))
  rw [he,hd.deriv,mul_one_div]
  exact div_le_div_of_nonneg_right (hh _) (sub_nonneg.mpr hab.le)

end LogCutoff

end
end ZilberPink.Energy.Dirichlet

/-!
## A cutoff with Dirichlet energy at most a constant divided by its log-width
-/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter
open MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LogCutoff

theorem step_cost :
    ∃ C : ℝ, ∀ a b : ℝ, a < b → Cost (step a b) (C/(b-a)) := by
  obtain ⟨D,hD,hd⟩ := exists_constant
  refine ⟨D^2*(2*Real.pi),fun a b h => ?_⟩
  have hp := sub_pos.mpr h
  obtain ⟨hi,hh⟩ := Cutoff.logPlateau_integral h.le
  obtain ⟨hr,hj⟩ := Cutoff.logRadial_integral hi
  refine of_bound (smooth h) (bounds a b) (hr.const_mul ((D/(b-a))^2)) (fun z => ?_) ?_
  · unfold rate Cutoff.logRadial
    by_cases hz : z = 0
    · subst z
      have he := inner h (z := 0) (by rw [norm_zero]; exact Real.exp_pos _)
      simp [he.fderiv_eq]
    rw [derivative h hz,div_pow]
    by_cases hc : Real.log ‖z‖ ∈ Icc a b
    · rw [Cutoff.logPlateau,indicator_of_mem hc,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Cutoff.deriv_profile_nn h _) (hd _ _ h _) _) (sq_nonneg _)
    rw [Cutoff.deriv_profile_zero h hc,Cutoff.logPlateau,indicator_of_notMem hc]
    simp
  rw [integral_const_mul,hj,hh]
  apply le_of_eq
  field_simp

def innerStep (t : ℝ) (p z : ℂ) := step (-2*t) (-t) (z-p)
def outside (t : ℝ) (z : ℂ) := 1-step t (2*t) z

def all (P : Finset ℂ) (t : ℝ) (z : ℂ) := outside t z * ∏ p ∈ P, innerStep t p z

theorem all_cost (P : Finset ℂ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → Cost (all P t) (C/t) := by
  classical
  obtain ⟨A,hA⟩ := step_cost
  induction P using Finset.induction with
  | empty =>
    refine ⟨A,fun t ht => ?_⟩
    have hh := (hA t (2*t) (by linarith only [ht])).complement
    rw [show 2*t-t = t by ring] at hh
    rw [show all ∅ t = outside t from funext fun _ => by simp [all]]
    exact hh
  | @insert p P hp ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨2*(C+A),fun t ht => ?_⟩
    have hh := (hA (-2*t) (-t) (by linarith only [ht])).translate p
    rw [show -t-(-2*t) = t by ring] at hh
    have he : all (insert p P) t = fun z => all P t z * innerStep t p z := by
      funext z
      unfold all
      rw [Finset.prod_insert hp]
      ring
    rw [he,mul_div_assoc,add_div]
    exact (hC t ht).mul hh

end LogCutoff

end
end ZilberPink.Energy.Dirichlet

/-! ## Combining the radial cutoffs -/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter
open MeasureTheory
open scoped Topology ContDiff
noncomputable section

open Metric
namespace LogCutoff

variable (P : Finset ℂ) {t : ℝ} (ht : 0 < t) {z : ℂ}

include ht in
theorem compact : HasCompactSupport (all P t) := by
  apply (isCompact_closedBall (0:ℂ) (Real.exp (2*t))).of_isClosed_subset (isClosed_tsupport _)
  intro u hu
  rw [mem_closedBall_zero_iff]
  by_contra! h
  have he := outer (show t < 2*t by linarith only [ht]) h
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hu
  filter_upwards [he] with v hv
  simp [all,outside,hv]

include ht in
theorem inside : tsupport (all P t) ⊆ (P : Set ℂ)ᶜ := by
  intro p hp hn
  have he := inner (show -2*t < -t by linarith only [ht]) (z := p-p) (by simp [Real.exp_pos])
  have hd : Continuous (fun u : ℂ => u-p) := continuous_id.sub continuous_const
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hp
  filter_upwards [(hd.tendsto p).eventually he] with u hu
  have hg : (∏ v ∈ P, innerStep t v u) = 0 := Finset.prod_eq_zero hn hu
  simp [all,hg]

theorem one (hz : z ∉ P) : ∀ᶠ t : ℝ in atTop, all P t =ᶠ[𝓝 z] fun _ => 1 := by
  have hf (p : (P : Set ℂ)) : ∀ᶠ t : ℝ in atTop, Real.exp (-t) < ‖z-p.val‖ := by
    have he : z ≠ p.val := fun h => hz (h.symm ▸ p.property)
    exact (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
      (eventually_lt_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr he)))
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_exp_atTop.eventually (eventually_gt_atTop ‖z‖),
    eventually_all.mpr hf] with t ht h₀ h₁
  have ha := inner (show t < 2*t by linarith only [ht]) h₀
  have hb (p : (P : Set ℂ)) : ∀ᶠ u in 𝓝 z, innerStep t p u = 1 :=
    ((continuous_id.sub continuous_const).tendsto z).eventually
      (outer (show -2*t < -t by linarith only [ht]) (h₁ p))
  filter_upwards [ha,eventually_all.mpr hb] with u hu hv
  have he : (∏ p ∈ P, innerStep t p u) = 1 := Finset.prod_eq_one fun p hp => hv ⟨p,hp⟩
  simp [all,he,outside,hu]

end LogCutoff

theorem exists_cutoffSequence (P : Finset ℂ) : Nonempty (CutoffSequence (P : Set ℂ)ᶜ) := by
  let t := fun n : ℕ => (n:ℝ)+1
  have hp (n) : 0 < t n := by unfold t; positivity
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun _ : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨C,hC⟩ := LogCutoff.all_cost P
  let ψ := fun n => LogCutoff.all P (t n)
  have hc (n) := hC (t n) (hp n)
  refine ⟨⟨ψ,fun n => (hc n).smooth,fun n => (hc n).bounded,fun n => LogCutoff.compact P (hp n),
    fun n => LogCutoff.inside P (hp n),fun z hz => ht.eventually (LogCutoff.one P hz),?_⟩⟩
  have h : Tendsto (fun n => C/t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  refine squeeze_zero (fun _ => integral_nonneg fun z => sq_nonneg _) (fun n => ?_) h
  exact (setIntegral_le_integral (hc n).integrable (.of_forall fun _ => sq_nonneg _)).trans (hc n).upper

end
end ZilberPink.Energy.Dirichlet
