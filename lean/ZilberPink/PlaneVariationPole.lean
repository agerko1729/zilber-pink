import ZilberPink.ACXGauge
import ZilberPink.ACBPower

/-! Uniform coordinates for the deleted finite points and infinity. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology
noncomputable section

abbrev Pole (P : Finset ℂ) := Option {z // z ∈ P}

namespace Pole

variable {P : Finset ℂ} (q : Pole P)

def u (q : Pole P) (z : ℂ) := match q with
  | none => z⁻¹
  | some p => z - p.val

def back (q : Pole P) (t : ℂ) := match q with
  | none => t⁻¹
  | some p => p.val + t

@[simp] theorem u_back (t : ℂ) : q.u (q.back t) = t := by cases q <;> simp [u,back]
@[simp] theorem back_u (z : ℂ) : q.back (q.u z) = z := by cases q <;> simp [u,back]

theorem analytic_back {t : ℂ} (ht : t ≠ 0) : AnalyticAt ℂ q.back t := by
  cases q
  · exact analyticAt_id.inv ht
  exact analyticAt_const.add analyticAt_id

theorem analytic_u {z : ℂ} (hz : q = none → z ≠ 0) : AnalyticAt ℂ q.u z := by
  cases q
  · exact analyticAt_id.inv (hz rfl)
  exact analyticAt_id.sub analyticAt_const

structure Radius (q : Pole P) where
  r : ℝ
  pos : 0 < r
  avoid : ∀ t ∈ finiteEnd 0 (2*r), q.back t ∉ P

theorem exists_radius : Nonempty q.Radius := by
  classical
  have h := Fuchsian.eventually_off (P.image q.u) 0
  obtain ⟨R,hR,hu⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨R/2,by positivity,fun t ht hb => ?_⟩
  have ht' : 0 < ‖t‖ ∧ ‖t‖ < R := by simpa [finiteEnd,show 2*(R/2) = R by ring] using ht
  exact hu (mem_ball_zero_iff.mpr ht'.2) (norm_pos_iff.mp ht'.1)
    (Finset.mem_image.mpr ⟨q.back t,hb,q.u_back t⟩)

def radius := Classical.choice q.exists_radius

def region : Set ℂ := {z | (q = none → z ≠ 0) ∧ ‖q.u z‖ < q.radius.r}

theorem opened : IsOpen q.region := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hv : ∀ᶠ t in 𝓝 z, q = none → t ≠ 0 := by
    by_cases h : q = none
    · exact (eventually_ne_nhds (hz.1 h)).mono fun _ ht _ => ht
    exact Eventually.of_forall fun _ hh => (h hh).elim
  exact hv.and ((q.analytic_u hz.1).continuousAt.norm.eventually_lt continuousAt_const hz.2)

theorem exterior (P : Finset ℂ) : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → z ∈ region (none : Pole P) := by
  let q : Pole P := none
  refine ⟨q.radius.r⁻¹,fun z hz => ?_⟩
  have hp := (inv_pos.mpr q.radius.pos).trans hz
  refine ⟨fun _ => norm_pos_iff.mp hp,?_⟩
  rw [u,norm_inv]
  exact (inv_lt_comm₀ hp q.radius.pos).mpr hz

theorem center {z : ℂ} (hz : z ∈ P) : z ∈ region (some ⟨z,hz⟩ : Pole P) := by
  exact ⟨by simp,by simpa [u] using (radius (some ⟨z,hz⟩ : Pole P)).pos⟩

theorem only_center {z : ℂ} (hz : z ∈ q.region) (hp : z ∈ P) : q = some ⟨z,hp⟩ := by
  have h : q.u z = 0 := by
    by_contra hn
    apply q.radius.avoid (q.u z) ⟨by simpa using norm_pos_iff.mpr hn,by
      rw [sub_zero]; exact hz.2.trans (by linarith [q.radius.pos])⟩
    rwa [q.back_u]
  cases q with
  | none => exact ((inv_ne_zero (hz.1 rfl)) h).elim
  | some p => exact congrArg some (Subtype.ext (sub_eq_zero.mp h).symm)

def scale : ℂ := (q.radius.r:ℂ) * Complex.I

theorem norm_scale : ‖q.scale‖ = q.radius.r := by
  simp [scale,abs_of_pos q.radius.pos]

theorem scale_ne : q.scale ≠ 0 := norm_pos_iff.mp (q.norm_scale.symm ▸ q.radius.pos)

def param (z : ℂ) : ℂ := q.u z / q.scale

theorem param_analytic {z : ℂ} (h : z ∈ q.region) : AnalyticAt ℂ q.param z :=
  (q.analytic_u h.1).div analyticAt_const q.scale_ne

theorem param_lt {z : ℂ} (h : z ∈ q.region) : ‖q.param z‖ < 1 := by
  rw [param,norm_div,q.norm_scale,div_lt_one q.radius.pos]
  exact h.2

theorem param_ne {z : ℂ} (h : z ∈ q.region) (hn : z ∉ P) : q.param z ≠ 0 := by
  refine div_ne_zero ?_ q.scale_ne
  cases q with
  | none => exact inv_ne_zero (h.1 rfl)
  | some p => exact sub_ne_zero.mpr (fun he => hn (he.symm ▸ p.property))

theorem param_back (t : ℂ) : q.param (q.back t) = t / q.scale := by rw [param,q.u_back]

theorem powerDisk_param (z : ℂ) : powerDisk 0 q.radius.r 1 (q.param z) = q.u z := by
  simp only [powerDisk,pow_one,zero_add,param]
  exact mul_div_cancel₀ _ q.scale_ne

theorem near_back : ∀ᶠ t in 𝓝[≠] (0:ℂ), q.back t ∈ q.region ∧ q.back t ∉ P := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 q.radius.pos)] with t ht hr
  have h := mem_ball_zero_iff.mp hr
  refine ⟨⟨?_,by rw [q.u_back]; exact h⟩,q.radius.avoid t ⟨by simpa using norm_pos_iff.mpr ht,?_⟩⟩
  · rintro rfl
    exact inv_ne_zero ht
  rw [sub_zero]
  exact h.trans (by linarith [q.radius.pos])

end Pole
end
end ZilberPink.Coordinates.PlaneVariation
