import ZilberPink.Base
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First-order imaginary displacement on an open cone

At a real value of a holomorphic tuple with nonzero differential,
some coordinate has imaginary part bounded below in absolute value
by a positive multiple of the parameter norm on an open cone.
-/

namespace ZilberPink.Coordinates.FieldCone

open Filter Set
open scoped Topology
noncomputable section

variable {d n r : ℕ} {f : Vec d → Vec r} {g : Vec d → Vec n}
    {L : Vec d →L[ℂ] Vec r} {j : Fin r} {ε : ℝ}

/-- Directions where the imaginary displacement of the differential
exceeds twice the desired lower bound. -/
def cone (L : Vec d →L[ℂ] Vec r) (j : Fin r) (ε : ℝ) : Set (Vec d) :=
  {t | 2 * ε * ‖t‖ < |(L t j).im|}

theorem isOpen_cone (L : Vec d →L[ℂ] Vec r) (j : Fin r) (ε : ℝ) : IsOpen (cone L j ε) :=
  isOpen_lt (continuous_const.mul continuous_norm)
    (Complex.continuous_im.comp ((continuous_apply j).comp L.continuous)).abs

theorem smul_mem {v : Vec d} (hv : v ∈ cone L j ε) {a : ℝ} (ha : 0 < a) :
    (a : ℂ) • v ∈ cone L j ε := by
  change 2 * ε * ‖v‖ < |(L v j).im| at hv
  change 2 * ε * ‖(a : ℂ) • v‖ < |(L ((a : ℂ) • v) j).im|
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,map_smul,Pi.smul_apply,smul_eq_mul,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos ha,mul_left_comm]
  exact mul_lt_mul_of_pos_left hv ha

theorem frequently_mem (h : (cone L j ε).Nonempty) : ∃ᶠ t in 𝓝 (0 : Vec d), t ∈ cone L j ε := by
  obtain ⟨v,hv⟩ := h
  have ht : Tendsto (fun a : ℝ => (a:ℂ) • v) (𝓝[>] 0) (𝓝 (0 : Vec d)) := by
    have hc : Continuous (fun a : ℝ => (a:ℂ) • v) := Complex.continuous_ofReal.smul continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ht.frequently
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  exact (ha.mono fun _ h => smul_mem hv h).frequently

/-- A real or imaginary coordinate unit vector gives a direction
where the imaginary part in some output coordinate changes. -/
theorem exists_direction (hL : L ≠ 0) :
    ∃ (i : Fin d) (j : Fin r) (v : Vec d),
      (v = Pi.single i 1 ∨ v = Complex.I • Pi.single i 1) ∧ ‖v‖ = 1 ∧ (L v j).im ≠ 0 := by
  have hn : ∃ i j, L (Pi.single i 1) j ≠ 0 := by
    by_contra! h
    apply hL
    have he : L.toLinearMap = 0 := by
      apply (Pi.basisFun ℂ (Fin d)).ext
      intro i
      rw [Pi.basisFun_apply]
      exact funext (h i)
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun he v
  obtain ⟨i,j,hij⟩ := hn
  let e : Vec d := Pi.single i 1
  have he : ‖e‖ = 1 := by simp [e,Pi.norm_single]
  by_cases h : (L e j).im = 0
  · refine ⟨i,j,Complex.I • e,Or.inr rfl,by simp [norm_smul,he],?_⟩
    rw [map_smul,Pi.smul_apply,smul_eq_mul,Complex.I_mul_im]
    exact fun h' => hij (Complex.ext h' h)
  exact ⟨i,j,e,Or.inl rfl,he,h⟩

theorem eventually_im (hf : DifferentiableAt ℂ f 0) (h₀ : star (f 0) = f 0) (hε : 0 < ε) (j : Fin r) :
    ∀ᶠ t in 𝓝 (0 : Vec d), t ∈ cone (fderiv ℂ f 0) j ε → ε * ‖t‖ < |(f t j).im| := by
  have hj : (f 0 j).im = 0 := Complex.conj_eq_iff_im.mp (congrFun h₀ j)
  have h := hf.hasFDerivAt.isLittleO.bound hε
  simp only [sub_zero] at h
  filter_upwards [h] with t ht hc
  let b := fderiv ℂ f 0 t
  have ha := (Complex.abs_im_le_norm ((f t - f 0 - b) j)).trans
    ((norm_le_pi_norm (f t - f 0 - b) j).trans ht)
  simp only [Pi.sub_apply,Complex.sub_im,hj,sub_zero] at ha
  change 2 * ε * ‖t‖ < |(b j).im| at hc
  have hb := abs_sub_abs_le_abs_sub (b j).im (f t j).im
  rw [abs_sub_comm] at hb
  linarith only [ha,hb,hc]

variable (hf : AnalyticAt ℂ f 0) (h₀ : star (f 0) = f 0) (hd : fderiv ℂ f 0 ≠ 0)

include hf h₀ hd

/-- The cone contains a coordinate ray. A single radius works for
all directions of that cone. -/
theorem exists_cone :
    ∃ (i : Fin d) (j : Fin r) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      (Pi.single i 1 ∈ cone (fderiv ℂ f 0) j ε ∨ Complex.I • Pi.single i 1 ∈ cone (fderiv ℂ f 0) j ε) ∧
      ∀ t ∈ cone (fderiv ℂ f 0) j ε, ‖t‖ < δ → ε * ‖t‖ < |(f t j).im| := by
  obtain ⟨i,j,v,hv,hn,hi⟩ := exists_direction hd
  let ε := |(fderiv ℂ f 0 v j).im| / 4
  have hε : 0 < ε := div_pos (abs_pos.mpr hi) (by norm_num)
  have hm : v ∈ cone (fderiv ℂ f 0) j ε := by
    change 2 * ε * ‖v‖ < |(fderiv ℂ f 0 v j).im|
    rw [hn]
    unfold ε
    linarith only [abs_pos.mpr hi]
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (eventually_im hf.differentiableAt h₀ hε j)
  refine ⟨i,j,ε,δ,hε,hδ,?_,?_⟩
  · rcases hv with he | he
    · exact Or.inl (he ▸ hm)
    exact Or.inr (he ▸ hm)
  exact fun t ht hn => h (mem_ball_zero_iff.mpr hn) ht

theorem frequently_im :
    ∃ (j : Fin r) (ε : ℝ), 0 < ε ∧ ∃ᶠ t in 𝓝 (0 : Vec d), ε * ‖t‖ < |(f t j).im| := by
  obtain ⟨i,j,ε,δ,hε,hδ,hc,h⟩ := exists_cone hf h₀ hd
  have hn : (cone (fderiv ℂ f 0) j ε).Nonempty := hc.elim (fun ht => ⟨_,ht⟩) (fun ht => ⟨_,ht⟩)
  refine ⟨j,ε,hε,((frequently_mem hn).and_eventually (Metric.ball_mem_nhds _ hδ)).mono ?_⟩
  exact fun t ht => h t ht.1 (mem_ball_zero_iff.mp ht.2)

/-- The same cone estimate relative to the displacement of any
holomorphic tuple, with a possibly smaller constant and radius. -/
theorem exists_cone_dist (hg : AnalyticAt ℂ g 0) :
    ∃ (i : Fin d) (j : Fin r) (ε η δ : ℝ), 0 < ε ∧ 0 < η ∧ 0 < δ ∧
      (Pi.single i 1 ∈ cone (fderiv ℂ f 0) j ε ∨ Complex.I • Pi.single i 1 ∈ cone (fderiv ℂ f 0) j ε) ∧
      ∀ t ∈ cone (fderiv ℂ f 0) j ε, ‖t‖ < δ → η * dist (g t) (g 0) < |(f t j).im| := by
  obtain ⟨i,j,ε,δ,hε,hδ,hc,he⟩ := exists_cone hf h₀ hd
  obtain ⟨K,U,hU,hK⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨ρ,hρ,h⟩ := Metric.mem_nhds_iff.mp hU
  have hpos : 0 < (K:ℝ) + 1 := by positivity
  refine ⟨i,j,ε,ε / ((K:ℝ) + 1),min δ ρ,hε,div_pos hε hpos,lt_min hδ hρ,hc,?_⟩
  intro t ht hn
  have hu := h (mem_ball_zero_iff.mpr (hn.trans_le (min_le_right _ _)))
  have hb : dist (g t) (g 0) ≤ (K:ℝ) * ‖t‖ := by
    simpa only [dist_zero_right] using hK.dist_le_mul t hu 0 (mem_of_mem_nhds hU)
  apply lt_of_le_of_lt _ (he t ht (hn.trans_le (min_le_left _ _)))
  rw [div_mul_eq_mul_div,div_le_iff₀ hpos,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans (by linarith only [norm_nonneg t])) hε.le

theorem frequently_im_dist (hg : AnalyticAt ℂ g 0) :
    ∃ (j : Fin r) (ε : ℝ), 0 < ε ∧ ∃ᶠ t in 𝓝 (0 : Vec d), ε * dist (g t) (g 0) < |(f t j).im| := by
  obtain ⟨i,j,ε,η,δ,_,hη,hδ,hc,h⟩ := exists_cone_dist hf h₀ hd hg
  have hn : (cone (fderiv ℂ f 0) j ε).Nonempty := hc.elim (fun ht => ⟨_,ht⟩) (fun ht => ⟨_,ht⟩)
  refine ⟨j,η,hη,((frequently_mem hn).and_eventually (Metric.ball_mem_nhds _ hδ)).mono ?_⟩
  exact fun t ht => h t ht.1 (mem_ball_zero_iff.mp ht.2)

end
end ZilberPink.Coordinates.FieldCone
