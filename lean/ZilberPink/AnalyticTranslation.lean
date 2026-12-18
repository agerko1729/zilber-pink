import Mathlib.Analysis.Analytic.Constructions
import ZilberPink.AnalyticFunctionSpace

/-!
# Analytic translation of a compact family

If a function is analytic at every point in a compact family, its
values on small translates of the family vary analytically in the
supremum norm. A finite partition of unity is used only in the
compact index variable.
-/

namespace ZilberPink.ComplexGerms

open Filter Set
open scoped Topology

noncomputable section

variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace K] [CompactSpace K]

private def constant : E →L[ℂ] C(K, E) where
  toFun := ContinuousMap.const K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

private def clip (u : C(K, E)) {r : ℝ} (hr : 0 < r) : C(K, E) :=
  ⟨fun x => (↑(r / max r ‖u x‖) : ℂ) • u x,
    (Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.max u.continuous.norm)
      (fun _ => (hr.trans_le (le_max_left _ _)).ne'))).smul u.continuous⟩

private theorem norm_clip_le (u : C(K, E)) {r : ℝ} (hr : 0 < r) :
    ‖clip u hr‖ ≤ r := by
  refine (ContinuousMap.norm_le _ hr.le).mpr fun x => ?_
  have hd : 0 < max r ‖u x‖ := hr.trans_le (le_max_left _ _)
  change ‖(↑(r / max r ‖u x‖) : ℂ) • u x‖ ≤ r
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr.le hd.le),
    div_mul_eq_mul_div, div_le_iff₀ hd]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

variable {f : E → ℂ}

private theorem translate_local (p : C(K, E)) {k : K} (hf : AnalyticAt ℂ f (p k)) :
    ∃ (w : C(K, ℝ)) (g : E → C(K, ℂ)), (∀ x, 0 ≤ w x) ∧ 0 < w k ∧
      AnalyticAt ℂ g 0 ∧ ∀ᶠ t in 𝓝 0, ∀ x, w x ≠ 0 → g t x = f (t + p x) := by
  have ha : AnalyticAt ℂ (fun t => f (t + p k)) 0 :=
    hf.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add _)
  obtain ⟨r, hr, _, h⟩ := Coordinates.Weierstrass.exists_analytic_pointwise ha
  obtain ⟨H, hH⟩ := h K
  let v := p - ContinuousMap.const K (p k)
  let w : C(K, ℝ) := ⟨fun x => max (r / 2 - ‖v x‖) 0, by fun_prop⟩
  let u := clip v (half_pos hr)
  let s := fun t => constant t + u
  have hs : AnalyticAt ℂ s 0 := ((constant (K := K) (E := E)).analyticAt 0).add analyticAt_const
  have h₀ : ‖s 0‖ < r := by
    simp only [s, map_zero, zero_add]
    exact (norm_clip_le _ _).trans_lt (half_lt_self hr)
  refine ⟨w, H ∘ s, fun _ => le_max_right _ _, ?_, (hH _ h₀.le).1.comp hs, ?_⟩
  · simpa [w, v] using half_pos hr
  filter_upwards [hs.continuousAt.norm.eventually_lt_const h₀] with t ht x hx
  have hx' : ‖v x‖ < r / 2 := by
    by_contra! hn
    exact hx (max_eq_right (sub_nonpos.mpr hn))
  have he : u x = v x := by
    change (↑(r / 2 / max (r / 2) ‖v x‖) : ℂ) • v x = v x
    rw [max_eq_left hx'.le, div_self (half_pos hr).ne', Complex.ofReal_one, one_smul]
  rw [Function.comp_apply, (hH _ ht.le).2]
  change f ((t + u x) + p k) = f (t + p x)
  rw [he, add_assoc]
  simp [v]

/-- Translations near zero are analytic as a map to continuous functions. -/
theorem analytic_translation (p : C(K, E)) (hf : ∀ k, AnalyticAt ℂ f (p k)) :
    ∃ H : E → C(K, ℂ), AnalyticAt ℂ H 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x, H t x = f (t + p x) := by
  classical
  choose w g hw hp ha hg using fun k => translate_local p (hf k)
  let U := fun k => {x | 0 < w k x}
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun k => isOpen_lt continuous_const (w k).continuous) (fun x _ => mem_iUnion.mpr ⟨x, hp x⟩)
  let W := ∑ k ∈ s, w k
  have hW (x : K) : 0 < W x := by
    obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    rw [show W x = ∑ k ∈ s, w k x by simp [W]]
    exact Finset.sum_pos' (fun j _ => hw j x) ⟨k, hk, hx⟩
  let b := fun k => (⟨fun x => (↑(w k x / W x) : ℂ), Complex.continuous_ofReal.comp
    ((w k).continuous.div W.continuous (fun x => (hW x).ne'))⟩ : C(K, ℂ))
  have hb (x : K) : ∑ k ∈ s, b k x = 1 := by
    change ∑ k ∈ s, (↑(w k x / W x) : ℂ) = 1
    simp only [div_eq_mul_inv]
    rw [← Complex.ofReal_sum, ← Finset.sum_mul, ← show W x = ∑ k ∈ s, w k x by simp [W],
      mul_inv_cancel₀ (hW x).ne', Complex.ofReal_one]
  let H := fun t => ∑ k ∈ s, b k * g k t
  refine ⟨H, Finset.analyticAt_fun_sum s (fun k _ => analyticAt_const.mul (ha k)), ?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun k _ => hg k)] with t ht x
  calc
    H t x = ∑ k ∈ s, b k x * g k t x := by simp [H]
    _ = ∑ k ∈ s, b k x * f (t + p x) := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases he : w k x = 0
      · simp [b, he]
      · rw [ht k hk x he]
    _ = _ := by rw [← Finset.sum_mul, hb, one_mul]

end
end ZilberPink.ComplexGerms
