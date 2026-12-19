import ZilberPink.YGFactors
import ZilberPink.YGGeometric
import ZilberPink.YXCore

/-!
# A cutoff on a punctured plane

Use radial transitions at the finite punctures and
one outer transition for the puncture at infinity.
-/

namespace ZilberPink.Energy.Cutoff

open Set Filter MeasureTheory
open scoped ContDiff

noncomputable section

def truncated (P : Finset ℂ) (R a : ℝ) : Set ℂ := Cut.core P (R/4) (2*a)

theorem mem_truncated {P : Finset ℂ} {R a : ℝ} {z : ℂ} :
    z ∈ truncated P R a ↔ ‖z‖ ≤ R ∧ ∀ p ∈ P, a ≤ dist z p := by
  unfold truncated Cut.core
  rw [show 4*(R/4) = R by ring,show 2*a/2 = a by ring]
  rfl

def punctured (P : Finset ℂ) (a b r R : ℝ) (z : ℂ) : ℝ :=
  (1 - radial r R z) * ∏ p ∈ P, radial a b (z-p)

variable {P : Finset ℂ} {a b r R T V : ℝ} {ρ : ℂ → ℝ} {z : ℂ}

theorem punctured_one (hab : a < b) (hrR : r < R) (h : z ∈ truncated P r b) :
    punctured P a b r R z = 1 := by
  obtain ⟨hr,hp⟩ := mem_truncated.mp h
  have hz : radial r R z = 0 := profile_zero hrR hr
  have he (p : ℂ) (hP : p ∈ P) : radial a b (z-p) = 1 :=
    profile_one hab (dist_eq_norm z p ▸ hp p hP)
  rw [punctured,hz,sub_zero,Finset.prod_eq_one he,mul_one]

theorem punctured_support (hab : a < b) (hrR : r < R) (h : punctured P a b r R z ≠ 0) :
    z ∈ truncated P R a := by
  refine mem_truncated.mpr ⟨?_,?_⟩
  · by_contra! hh
    have he : radial r R z = 1 := profile_one hrR hh.le
    exact h (by simp [punctured,he])
  · intro p hp
    by_contra! hh
    have hz : radial a b (z-p) = 0 := profile_zero hab (dist_eq_norm z p ▸ hh.le)
    have he := Finset.prod_eq_zero (f := fun u => radial a b (z-u)) hp hz
    exact h (by rw [punctured,he,mul_zero])

theorem punctured_cost (ha : 0 < a) (hab : a < b) (hr : 0 < r) (hrR : r < R)
    (hm : Measurable ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hin : ∀ p ∈ P, ∀ z, dist z p ∈ Icc a b → ρ z ≤ 1/(T*dist z p))
    (hout : ∀ z, ‖z‖ ∈ Icc r R → ρ z ≤ 1/(T*‖z‖)) :
    Cost ρ (punctured P a b r R) (2*Real.pi*(P.card+1)/T) := by
  have hi (p : ℂ) (hp : p ∈ P) : Cost ρ (fun z => radial a b (z-p)) (2*Real.pi/T) := by
    apply Cost.translate p
    refine Cost.radial ha hab (hm.comp (measurable_id.add measurable_const)) (fun _ => hn _) ?_
    intro z hz
    have h : dist (z+p) p = ‖z‖ := by rw [dist_eq_norm,add_sub_cancel_right]
    simpa only [h] using hin p hp (z+p) (h.symm ▸ hz)
  have ho := (Cost.radial hr hrR hm hn hout).complement
  rw [show 2*Real.pi*(P.card+1)/T = 2*Real.pi/T + (P.card:ℝ)*(2*Real.pi/T) by ring]
  exact ho.mul (Cost.prod P _ hi hm hn) hm hn

theorem planarCutoff_punctured (ha : 0 < a) (hab : a < b) (hr : 0 < r) (hrR : r < R)
    (hm : Measurable ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hc : ContinuousOn ρ (P : Set ℂ)ᶜ) (hp : ∀ z ∉ P, 0 < ρ z)
    (hin : ∀ p ∈ P, ∀ z, dist z p ∈ Icc a b → ρ z ≤ 1/(T*dist z p))
    (hout : ∀ z, ‖z‖ ∈ Icc r R → ρ z ≤ 1/(T*‖z‖))
    (harea : (∫ z in truncated P R a, (ρ z)^2) ≤ V*(P.card+1)) :
    PlanarCutoff (P : Set ℂ)ᶜ (truncated P R a) (punctured P a b r R) ρ (P.card+1) T (2*Real.pi) V := by
  have h := punctured_cost ha hab hr hrR hm hn hin hout
  refine ⟨Cut.core_compact,Cut.core_avoids (by positivity),
    ((h.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz).locallyLipschitzOn,fun z _ => h.bounded z,
    fun _ _ hz => punctured_support hab hrR hz,hm,hc,hp,harea,?_⟩
  exact (setIntegral_le_integral h.integrable (.of_forall fun z => mul_nonneg (hn z) (norm_nonneg _))).trans h.le

end
end ZilberPink.Energy.Cutoff
