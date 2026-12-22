import ZilberPink.CommonPole.Disks
import ZilberPink.LegendreModularOrbits
import ZilberPink.SeparatedSpectrumPower

/-!
# Common analytic lifts of analytic modular invariants

A power substitution handles ramified values as well as regular values.
-/

namespace ZilberPink.IncidenceCount

open Filter Legendre Legendre.Delta Coordinates
open scoped Topology
noncomputable section

private theorem lift_one (x : ℂ) :
    ∃ (d : ℕ) (τ : ℂ → ℂ), 0 < d ∧ AnalyticAt ℂ τ 0 ∧
      ∀ᶠ t in 𝓝 0, 0 < (τ t).im ∧ J (τ t)+768=x+t^d := by
  have value (u : ℂ) : ∃ z : ℂ, 0 < z.im ∧ J z+768=u := by
    obtain ⟨y,hy,hy',rfl⟩ := exists_jInvariant u
    exact ⟨_,(Patch.pick y).positive_value (Patch.covers hy hy'),J_patch _ (Patch.covers hy hy')⟩
  obtain ⟨z,hz,hx⟩ := value x
  let f := fun t : Vec 1 => J (z+t 0)
  have ha : AnalyticAt ℂ f 0 := (modular_J.analytic z hz).comp_of_eq
    (analyticAt_const.add (analyticAt_pi_iff.mp analyticAt_id 0)) (add_zero z)
  have hc : ¬ ∀ᶠ t in 𝓝 0, f t = f 0 := by
    intro he
    have ht : Tendsto (fun u : ℂ => fun _ : Fin 1 => u-z) (𝓝 z) (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simpa using (tendsto_id (α:=ℂ) (x:=𝓝 z)).sub_const z
    have hh : ∀ᶠ u in 𝓝 z, J u = J z := by simpa [f] using ht.eventually he
    obtain ⟨w,hw,hy⟩ := value (x+1)
    have hp : AnalyticOnNhd ℂ J {u | 0 < u.im} := modular_J.analytic
    have h := hp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected hz hh hw
    rw [h,hx] at hy
    simp at hy
  obtain ⟨d,g,hd,hg,h₀,he⟩ := Separation.ray_of_nonconstant ha hc
  let τ := fun t => z + g t 0
  have hτ : AnalyticAt ℂ τ 0 := analyticAt_const.add (analyticAt_pi_iff.mp hg 0)
  have hpos : ∀ᶠ t in 𝓝 0, 0 < (τ t).im :=
    (Complex.continuous_im.continuousAt.comp hτ.continuousAt).eventually (lt_mem_nhds (by simpa [τ,h₀] using hz))
  refine ⟨d,τ,hd,hτ,?_⟩
  filter_upwards [he,hpos] with t ht hp
  refine ⟨hp,?_⟩
  simp only [f,Pi.zero_apply,add_zero] at ht
  rw [←hx,←ht]
  unfold τ
  ring

private theorem lift_analytic {a : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ a x) :
    ∃ (d : ℕ) (τ : ℂ → ℂ), 0 < d ∧ AnalyticAt ℂ τ 0 ∧
      ∀ᶠ t in 𝓝 0, 0 < (τ t).im ∧ J (τ t)+768=a (x+t^d) := by
  obtain ⟨d,τ,hd,hτ,h⟩ := lift_one (a x)
  let s := fun t : ℂ => x+t^d
  have hs : AnalyticAt ℂ s 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hs₀ : s 0 = x := by simp [s,hd.ne']
  have ht : Tendsto s (𝓝 0) (𝓝 x) := by simpa only [hs₀] using hs.continuousAt.tendsto
  by_cases hc : ∀ᶠ t in 𝓝 x, a t = a x
  · refine ⟨d,fun _ => τ 0,hd,analyticAt_const,?_⟩
    filter_upwards [ht.eventually hc] with t he
    change _ ∧ _ = a (s t)
    rw [he]
    simpa [hd.ne'] using h.self_of_nhds
  have ha' : AnalyticAt ℂ (fun z => a z - a x) x := ha.sub analyticAt_const
  obtain ⟨n,g,hg,hg₀,he⟩ := ha'.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by simpa only [sub_eq_zero] using hc)
  have hn : n ≠ 0 := by
    intro hv
    have hh := he.self_of_nhds
    rw [sub_self,hv,pow_zero,one_smul] at hh
    exact hg₀ hh.symm
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (g x) hd
  have hz₀ : z ≠ 0 := fun h => hg₀ (by rw [←hz,h,zero_pow hd.ne'])
  obtain ⟨q,hq,_,_,hpow⟩ := ComplexGerms.Arc.power_inverse hd hz₀
  rw [hz] at hq hpow
  let f := fun t => t^n*q (g (s t))
  have hf : AnalyticAt ℂ f 0 := (analyticAt_id.pow n).mul ((hq.comp hg).comp_of_eq hs hs₀)
  have hf₀ : f 0 = 0 := by simp [f,hn]
  have hu : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hf₀] using hf.continuousAt.tendsto
  refine ⟨d,fun t => τ (f t),hd,hτ.comp_of_eq hf hf₀,?_⟩
  filter_upwards [hu.eventually h,ht.eventually he,ht.eventually (hg.continuousAt.eventually hpow)]
    with t h' he' hg'
  refine ⟨h'.1,?_⟩
  have hk : (f t)^d = (s t-x)^n*g (s t) := by
    unfold f
    rw [mul_pow,hg',show s t-x = t^d by simp [s],←pow_mul,←pow_mul,mul_comm n]
  rw [h'.2,hk]
  change a x + (s t-x)^n*g (s t) = a (s t)
  simp only [smul_eq_mul] at he'
  linear_combination -he'

theorem interior_lifts {ι : Type} [Fintype ι] (x : ℂ) (a : ι → ℂ → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (a i) x) :
    ∃ (d : ℕ) (τ : ℂ → ι → ℂ), 0 < d ∧ (∀ i, AnalyticAt ℂ (fun z => τ z i) 0) ∧
      ∀ᶠ z in 𝓝 0, ∀ i, 0 < (τ z i).im ∧ J (τ z i)+768=a i (x+z^d) := by
  classical
  choose n f hn hf he using fun i => lift_analytic (ha i)
  let d := ∏ i, n i
  have hd : 0 < d := Finset.prod_pos fun i _ => hn i
  choose k hk using fun i => show n i ∣ d from Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  have h₀ (i) : (0:ℂ)^k i = 0 := zero_pow (fun h => hd.ne' (by rw [hk i,h,mul_zero]))
  have hp (i) : AnalyticAt ℂ (fun z : ℂ => z^k i) 0 := analyticAt_id.fun_pow _
  refine ⟨d,fun z i => f i (z^k i),hd,fun i => (hf i).comp_of_eq (hp i) (h₀ i),eventually_all.mpr fun i => ?_⟩
  have ht : Tendsto (fun z : ℂ => z^k i) (𝓝 0) (𝓝 0) := by
    simpa only [h₀ i] using (hp i).continuousAt.tendsto
  filter_upwards [ht.eventually (he i)] with z hz
  refine ⟨hz.1,?_⟩
  rw [hz.2,←pow_mul,mul_comm (k i),←hk i]

open Legendre.CM

/-- Both columns are controlled in any markings bounded away from the
real axis. The period norms may grow with the budget. -/
theorem match_entry_bound {ε R : ℝ} {A : MatZ} {z w : ℂ} (hε : 0 < ε) (hR : 1 ≤ R)
    (hz : ε ≤ z.im) (hw : ε ≤ w.im) (hz' : ‖z‖ ≤ R) (hw' : ‖w‖ ≤ R)
    (ha : 0 < A.det) (he : frac A z = w) (i j : Fin 2) :
    |(A i j:ℝ)| ≤ ε⁻¹*(A.det:ℝ)*R^2 := by
  have hp := hε.trans_le hz
  have hN : (1:ℝ) ≤ A.det := by exact_mod_cast (show (1:ℤ) ≤ A.det by omega)
  let T := (A.det:ℝ)*z.im/ε
  have hT : 1 ≤ T := (le_div_iff₀ hε).mpr (by nlinarith only [hp,hz,hN])
  have hs : ‖Legendre.CM.row A z 1‖^2 ≤ T := by
    rw [←he,frac_im,←Complex.sq_norm,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (row_ne ha hp)))] at hw
    exact (le_div_iff₀ hε).mpr (by rwa [mul_comm])
  have hden : ‖Legendre.CM.row A z 1‖ ≤ T := by nlinarith only [hs,hT]
  have hr : ‖Legendre.CM.row A z i‖ ≤ R*T := by
    fin_cases i
    · change ‖Legendre.CM.row A z 0‖ ≤ R*T
      rw [(div_eq_iff (row_ne ha hp)).mp he,norm_mul]
      exact mul_le_mul hw' hden (norm_nonneg _) (by linarith)
    exact hden.trans (le_mul_of_one_le_left (by linarith) hR)
  have hb : |(A i j:ℝ)| * z.im ≤ R*‖Legendre.CM.row A z i‖ := by
    fin_cases j
    · have hi := Complex.abs_im_le_norm (Legendre.CM.row A z i)
      rw [show (Legendre.CM.row A z i).im = (A i 0:ℝ)*z.im by simp [Legendre.CM.row],abs_mul,abs_of_pos hp] at hi
      exact hi.trans (le_mul_of_one_le_left (norm_nonneg _) hR)
    have hi := Complex.abs_im_le_norm (star z * Legendre.CM.row A z i)
    have hh : (star z * Legendre.CM.row A z i).im = -((A i 1:ℝ)*z.im) := by
      simp [Legendre.CM.row,Complex.mul_im,Complex.mul_re]
      ring
    rw [hh,abs_neg,abs_mul,abs_of_pos hp,norm_mul,norm_star] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right hz' (norm_nonneg _))
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ R*‖Legendre.CM.row A z i‖ := hb
    _ ≤ R*(R*T) := mul_le_mul_of_nonneg_left hr (by linarith)
    _ = _ := by unfold T; ring

end
end ZilberPink.IncidenceCount

/-!
# Uniform counting charts near each finite invariant

The common power parameter maps a small disk onto a neighborhood
of the center. Its inverse values can be chosen independently.
-/

namespace ZilberPink.IncidenceCount

open Filter Metric Legendre
open scoped Topology
noncomputable section
variable {q₀ : ℕ}

theorem fits_interior {a : Fin q₀ → ℂ → ℂ}
    (ha : ∀ i x, AnalyticAt ℂ (a i) x) (hi : GermFree a) (Λ : Finset ℕ) (x : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M C, Fits a Λ M C (ball x δ) := by
  classical
  obtain ⟨d,τ,hd,hτ,hJ⟩ := interior_lifts x a (fun i => ha i x)
  let f := fun z : ℂ => x+z^d
  have h₀ : f 0 = x := by simp [f,hd.ne']
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.add (analyticAt_id.fun_pow d)
  have hn : ¬ ∀ᶠ z in 𝓝 0, f z = f 0 := by
    intro hh
    obtain ⟨z,hz,he⟩ := (eventually_mem_nhdsWithin.and
      (hh.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0))).exists
    exact pow_ne_zero d hz ((add_left_cancel he).trans (zero_pow hd.ne'))
  have hind (P : MvPolynomial (Fin q₀) ℂ) (h : ∀ᶠ t in 𝓝 0, MvPolynomial.eval (τ t) P = 0) : P = 0 :=
    hi hf hn hJ h
  obtain ⟨ρ,hρ,M,A,hA⟩ := chart_list (Λ:=Λ) (fun L _ => chart_at hτ (forms_independent (L:=L) hind))
  let r := min 1 (ρ/3)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr₁ : r ≤ 1 := min_le_left ..
  have hr₂ : 3*r ≤ ρ := by linarith [show r ≤ ρ/3 from min_le_right ..]
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨K,U,hU,hK⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨B,hB⟩ := Finite.exists_le fun i => max (τ 0 i).im⁻¹ ‖τ 0 i‖
  let C := 1 + max (max A K) (max B 0)
  have hC : 1 ≤ C := le_add_of_nonneg_right ((le_max_right B 0).trans (le_max_right ..))
  have hcA : A ≤ C := by unfold C; grind
  have hcK : (K:ℝ) ≤ C := by unfold C; grind
  have hcB : B < C := by unfold C; grind
  have ht : ∀ᶠ z in 𝓝 0, ∀ i, C⁻¹ ≤ (τ z i).im ∧ ‖τ z i‖ ≤ C ∧ Delta.J (τ z i)+768=a i (f z) := by
    apply eventually_all.mpr
    intro i
    have hp := (hJ.self_of_nhds i).1
    have hi' : C⁻¹ < (τ 0 i).im := by
      have h := ((le_max_left _ _).trans (hB i)).trans_lt hcB
      simpa only [inv_inv] using (inv_strictAnti₀ (inv_pos.mpr hp) h)
    have hj := ((le_max_right _ _).trans (hB i)).trans_lt hcB
    have hh := (hτ i).continuousAt
    filter_upwards [hJ,(Complex.continuous_im.continuousAt.comp hh).eventually (lt_mem_nhds hi'),
      hh.norm.eventually (gt_mem_nhds hj)] with z hz hlow hhigh
    exact ⟨hlow.le,hhigh.le,(hz i).2⟩
  have ho := hf.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  rw [h₀] at ho
  let W := {z : ℂ | ‖z‖ < r ∧ z ∈ U ∧ ∀ i, C⁻¹ ≤ (τ z i).im ∧ ‖τ z i‖ ≤ C ∧ Delta.J (τ z i)+768=a i (f z)}
  have hW : W ∈ 𝓝 0 := by
    filter_upwards [ball_mem_nhds (0:ℂ) hr,hU,ht] with z hz hu hv
    exact ⟨mem_ball_zero_iff.mp hz,hu,hv⟩
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (ho (image_mem_map hW))
  choose! v hv he using show ∀ i ∈ ball x δ, ∃ z ∈ W, f z = i from hs
  let u := fun i => v i / (r:ℂ)
  have hu (i) : (r:ℂ)*u i = v i := mul_div_cancel₀ _ hrc
  have hlarge (i : ℂ) : C ≤ C*(1+‖i‖) := le_mul_of_one_le_right (by positivity) (by simp)
  refine ⟨δ,hδ,M,C,hC,fun z => τ ((r:ℂ)*z),u,?_,?_,?_,?_⟩
  · intro L hL
    simpa only [zero_add] using ((hA L hL).scale hr hr₂).mono le_rfl le_rfl hcA
  · intro i hi
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_le_one hr]
    exact (hv i hi).1.le
  · intro i hi l
    obtain ⟨hl,hb,hh⟩ := (hv i hi).2.2 l
    rw [he i hi] at hh
    dsimp only
    rw [hu]
    exact ⟨hl,hb.trans (hlarge i),hh⟩
  intro i hi j hj
  have h := hK.dist_le_mul (v i) (hv i hi).2.1 (v j) (hv j hj).2.1
  rw [he i hi,he j hj,dist_eq_norm,dist_eq_norm,←hu i,←hu j,←mul_sub,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hr.le] at h
  exact h.trans (mul_le_mul (hcK.trans (hlarge i))
    (mul_le_of_le_one_left (norm_nonneg _) hr₁) (by positivity) (by positivity))

end
end ZilberPink.IncidenceCount
