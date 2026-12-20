import ZilberPink.PlaneBundleExtract
import ZilberPink.PlaneBundleGlobal

/-!
# Birkhoff–Grothendieck splitting from sections spanning one fiber
-/

namespace ZilberPink.Coordinates.PlaneBundle.Atlas

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {A : Atlas r} {E : A.Frame} {a : Fin r → ℤ} {K : ℂ → Mat r}

private theorem split_aux (n : ℕ) (h : E.degrees a K) {b : ℂ → ℂ}
    (hb : AnalyticAt ℂ b 0) (hn : b 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), (K t).det = t^n * b t) : Nonempty A.Splitting := by
  induction n generalizing E a K b with
  | zero =>
    have ht : ∀ᶠ t in 𝓝 (0:ℂ), (K t).det = b t := by
      apply ((analytic_det h.1).frequently_eq_iff_eventually_eq hb).mp
      simpa only [pow_zero,one_mul] using he.frequently
    exact ⟨⟨E,a,K,h,ht.self_of_nhds.trans_ne hn⟩⟩
  | succ n ih =>
    by_cases hz : (K 0).det = 0
    · obtain ⟨G,d,T,c,hd,hc,ht⟩ := h.extract hz
      refine ih hd (b := fun t => c * b t) (analyticAt_const.mul hb) (mul_ne_zero hc hn) ?_
      filter_upwards [he,self_mem_nhdsWithin] with t h₁ h₂
      apply mul_left_cancel₀ (show t ≠ 0 from h₂)
      rw [ht,h₁,pow_succ]
      ring
    exact ⟨⟨E,a,K,h,hz⟩⟩

theorem Frame.exists_splitting (E : A.Frame) : Nonempty A.Splitting := by
  obtain ⟨a,K,h,hi⟩ := E.exists_degrees
  have hh : ¬ ∀ᶠ t in 𝓝 (0:ℂ), (K t).det = 0 := by
    intro h'
    obtain ⟨_,hh,hz⟩ := (hi.and (h'.filter_mono nhdsWithin_le_nhds)).exists
    exact hh hz
  obtain ⟨n,b,hb,hn,he⟩ := (analytic_det h.1).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hh
  refine split_aux n h hb hn ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  simpa only [sub_zero,smul_eq_mul] using ht

theorem splitting_of_spanning_sections (A : Atlas r) {x : ℂ}
    (h : ∀ v : Vec r, ∃ s : ℂ → Vec r, s x = v ∧ A.Holomorphic s ∧ A.PolynomialGrowth s) :
    Nonempty A.Splitting :=
  (A.frame_of_spanning_sections h).some.exists_splitting

end
end ZilberPink.Coordinates.PlaneBundle.Atlas
