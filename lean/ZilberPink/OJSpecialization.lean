import ZilberPink.OJRational
import ZilberPink.OJColumn
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Removing a common zero of the polynomially transformed line

For an analytic scale, the transformed direct-sum wedge
is a power of the parameter times a holomorphic unit times
the extended wedge. The value of this last wedge at zero
represents the full jet submodule.
-/

/-!
## Holomorphic extension of the interpolated columns

A holomorphic parameter with u(s) / s tending to one has
an analytic unit as this quotient. The exact Taylor remainder
then removes all apparent poles of the interpolated columns.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter
open scoped Topology

noncomputable section

variable {l r h : ℕ} {a : Fin l → ℂ} {B : Frame r h} {u : ℂ → ℂ}

theorem scale_of_deriv (h : HasDerivAt u 1 0) (h₀ : u 0 = 0) : Scale u := by
  unfold Scale
  simpa only [zero_add,h₀,sub_zero,smul_eq_mul,inv_mul_eq_div] using h.tendsto_slope_zero

theorem Scale.factor (h : Scale u) (ha : AnalyticAt ℂ u 0) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V 0 = 1 ∧ ∀ s, u s = s * V s := by
  have h₀ : u 0 = 0 := by
    have ht := h.mul (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))
    have he : (fun s => u s / s * s) =ᶠ[𝓝[≠] 0] u := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_mul_cancel₀ _ hs
    exact (tendsto_nhds_unique_of_eventuallyEq (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ht he.symm).trans (mul_zero _)
  obtain ⟨V,hV,he⟩ := ha.exists_eq_sum_add_pow_mul 1
  have hw (s) : u s = s * V s := by simpa [h₀] using he s
  refine ⟨V,hV,?_,hw⟩
  apply tendsto_nhds_unique_of_eventuallyEq (hV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hw, mul_div_cancel_left₀ _ hs]

def extendedColumn (a : Fin l → ℂ) (u : ℂ → ℂ) (B : Frame r h) (s : ℂ) : Index l h → Index l r → ℂ :=
  if s = 0 then column B else sampledColumn a (u s) s B

theorem analytic_extendedColumn (ha : Function.Injective a) (hu : Scale u) (hau : AnalyticAt ℂ u 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) : AnalyticAt ℂ (extendedColumn a u B) 0 := by
  obtain ⟨V,hV,h₀,hv⟩ := hu.factor hau
  have hn : V 0 ≠ 0 := h₀.trans_ne one_ne_zero
  refine analyticAt_pi_iff.mpr fun k => analyticAt_pi_iff.mpr fun p => ?_
  let j := p.1
  let f := fun s => shifted B k s p.2
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mp (analytic_shifted hB k) _
  obtain ⟨R,hR,he⟩ := interpolate_remainder ha hf j
  have hh : AnalyticAt ℂ (fun s => (V s)⁻¹^j.val * (coeff f j + s^(l-j.val) * R s)) 0 :=
    ((hV.inv hn).pow _).mul (analyticAt_const.add ((analyticAt_id.pow _).mul hR))
  apply hh.congr
  filter_upwards [hV.continuousAt.eventually_ne hn] with s hs
  by_cases hz : s = 0
  · subst s
    simp only [extendedColumn, ite_true, h₀, inv_one, one_pow,
      zero_pow (by omega : l-j.val ≠ 0), zero_mul, add_zero, one_mul]
    rfl
  rw [extendedColumn, if_neg hz]
  change _ = interpolate a (u s) s f j
  rw [he s (u s) (by rw [hv]; exact mul_ne_zero hz hs)]
  have ht : s / u s = (V s)⁻¹ := by
    rw [hv, div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hz, mul_one]
  rw [ht]

end
end ZilberPink.OrbitDescent.Jet

/-! ## Extracting a unit and specializing -/

namespace ZilberPink.OrbitDescent.Jet

open Filter Matrix
open scoped Topology

noncomputable section

variable {l r h : ℕ} {a : Fin l → ℚ} {B : Frame r h} {u : ℂ → ℂ}

theorem analytic_plucker {C : ℂ → Index l h → Space l r} (hc : AnalyticAt ℂ C 0) :
    AnalyticAt ℂ (fun s => plucker (C s)) 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [plucker, wedge, Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun w _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun k _ => ?_
  exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hc (finProdFinEquiv.symm k)) (i (w k))

theorem analytic_directColumn (a : Fin l → ℂ) (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) :
    AnalyticAt ℂ (fun s => directColumn a s B) 0 := by
  refine analyticAt_pi_iff.mpr fun k => analyticAt_pi_iff.mpr fun p => ?_
  simp only [directColumn_apply]
  by_cases he : p.1 = k.1
  · simp only [if_pos he]
    have ha : AnalyticAt ℂ (fun s : ℂ => a p.1 * s) 0 := analyticAt_const.mul analyticAt_id
    exact (hB p.2 k.2).comp_of_eq ha (mul_zero _)
  · simp only [if_neg he]
    exact analyticAt_const

def transformed (a : Fin l → ℚ) (u : ℂ → ℂ) (B : Frame r h) (s : ℂ) : PluckerVector l r h :=
  ((clearedOperator a r (l*h)).map (evaluate (u s))).mulVec (plucker (directColumn (rationalNodes a) s B))

theorem analytic_transformed (a : Fin l → ℚ) (hu : AnalyticAt ℂ u 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) : AnalyticAt ℂ (transformed a u B) 0 := by
  have hd := analytic_plucker (analytic_directColumn (rationalNodes a) hB)
  refine analyticAt_pi_iff.mpr fun i => ?_
  unfold transformed mulVec dotProduct
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (hu.aeval_polynomial (clearedOperator a r (l*h) i j)).mul (analyticAt_pi_iff.mp hd j)

private theorem extract_unit {I : Type} [Fintype I] {A C : ℂ → I → ℂ}
    (hA : AnalyticAt ℂ A 0) (hC : AnalyticAt ℂ C 0) (hn : C 0 ≠ 0)
    (he : ∀ᶠ s in 𝓝[≠] 0, ∃ c : ℂ, c ≠ 0 ∧ A s = c • C s) :
    ∃ (m : ℕ) (v : ℂ → ℂ), AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, A s = (s^m * v s) • C s := by
  obtain ⟨i,hi⟩ : ∃ i, C 0 i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let b := fun s => A s i / C s i
  have hc := analyticAt_pi_iff.mp hC i
  have hb : AnalyticAt ℂ b 0 := (analyticAt_pi_iff.mp hA i).div hc hi
  have hh : ∀ᶠ s in 𝓝[≠] 0, b s ≠ 0 ∧ A s = b s • C s := by
    filter_upwards [he, (hc.continuousAt.eventually_ne hi).filter_mono nhdsWithin_le_nhds] with s he hi
    obtain ⟨c,hn,hc⟩ := he
    have h : b s = c := by simp [b,hc,hi]
    rw [h]
    exact ⟨hn,hc⟩
  have he₀ : A 0 = b 0 • C 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hb.smul hC).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hh.mono fun _ h => h.2)
  have hf : analyticOrderAt b 0 ≠ ⊤ := by
    intro he
    have hz := analyticOrderAt_eq_top.mp he
    obtain ⟨s,hs,he⟩ := (hh.and (hz.filter_mono nhdsWithin_le_nhds)).exists
    exact hs.1 he
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hf
  obtain ⟨v,hv,hn,he⟩ := hb.analyticOrderAt_eq_natCast.mp hm.symm
  refine ⟨m,v,hv,hn,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hh,he] with s hh he
  simp only [sub_zero,smul_eq_mul] at he
  rw [← he]
  by_cases hs : s = 0
  · rwa [hs]
  exact (hh hs).2

theorem rational_specialization (ha : Function.Injective a) (hu : Scale u) (hau : AnalyticAt ℂ u 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) (hi : LinearIndependent ℂ (B 0).col) :
    ∃ (m : ℕ) (v : ℂ → ℂ) (C : ℂ → PluckerVector l r h),
      AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ AnalyticAt ℂ C 0 ∧ C 0 = plucker (column (l := l) B) ∧
      Represents (C 0) (jetSpace l B) ∧ C 0 ≠ 0 ∧
      (∀ᶠ s in 𝓝[≠] 0, Represents (C s) (sampledSpace (rationalNodes a) (u s) s B)) ∧
      ∀ᶠ s in 𝓝 0, transformed a u B s = (s^m * v s) • C s := by
  let C := fun s => plucker (extendedColumn (rationalNodes a) u B s)
  have hC : AnalyticAt ℂ C 0 :=
    analytic_plucker (analytic_extendedColumn (rationalNodes_injective ha) hu hau hB)
  have he : C 0 = plucker (column (l := l) B) := by simp only [C,extendedColumn,ite_true]
  obtain ⟨hm,_,hz,hn⟩ := plucker_specialization (rationalNodes_injective ha) hu hB hi
  rw [← he] at hz hn
  have hs : ∀ᶠ s in 𝓝[≠] 0, C s = plucker (sampledColumn (rationalNodes a) (u s) s B) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [C,extendedColumn,if_neg (show s ≠ 0 from hs)]
  have hr : ∀ᶠ s in 𝓝[≠] 0, ∃ c : ℂ, c ≠ 0 ∧ transformed a u B s = c • C s := by
    filter_upwards [hs,rational_interpolation_direct ha hu hB hi] with s hs hr
    rw [hs]
    exact hr
  obtain ⟨m,v,hv,hv₀,hf⟩ := extract_unit (analytic_transformed a hau hB) hC hn hr
  exact ⟨m,v,C,hv,hv₀,hC,he,hz,hn,(hs.and hm).mono fun s h => h.1.symm ▸ h.2,hf⟩

end
end ZilberPink.OrbitDescent.Jet
