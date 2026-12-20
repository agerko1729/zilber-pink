import ZilberPink.ProjectiveBranchesAgreement

/-! Projective analytic continuation of the second row of a fundamental matrix. -/

namespace ZilberPink.ProjectiveBranches

open Set Function Matrix Coordinates Filter unitInterval
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Fuchsian Infinitesimal

abbrev row (U : ℂ → Mat 2) : Row := fun z j => U z 1 j

theorem analytic_row {U : ℂ → Mat 2} {z : ℂ} (h : AnalyticAt ℂ U z) :
    AnalyticAt ℂ (row U) z :=
  analyticAt_pi_iff.mpr fun j => FilteredLine.analytic_entry h 1 j

theorem row_ne_zero {U : ℂ → Mat 2} {z : ℂ} (h : (U z).det ≠ 0) : row U z ≠ 0 :=
  fun hh => h (Matrix.det_eq_zero_of_row_eq_zero 1 fun j => congrFun hh j)

theorem fundamental_branches {D : Set ℂ} {x : D} (γ : Path x x) {A U : ℂ → Mat 2}
    (ha : AnalyticOnNhd ℂ A D) (hu : ∀ᶠ t in 𝓝 x.val, LinearAt A U t) (hd : (U x.val).det ≠ 0) :
    ∃ F : I → Row, (∀ s, AnalyticAt ℂ (F s) (γ s).val ∧ F s (γ s).val ≠ 0) ∧
      (∀ s, ∀ᶠ t in 𝓝 s, Agrees (γ t).val (F s) (F t)) ∧
      F 0 =ᶠ[𝓝 x.val] row U ∧ F 1 =ᶠ[𝓝 x.val] row (fun t => U t * returnMatrix A γ (U x.val)) := by
  obtain ⟨v,hv,h₀,_⟩ := (linearTable ha).transport.continuation γ (U x.val)
  have hh (s) := hv.linear_det ha (h₀.symm ▸ hd) s
  choose G hG hg using show ∀ s, ∃ F, (∀ᶠ z in 𝓝 (γ s).val, LinearAt A F z) ∧
    ∀ᶠ t in 𝓝 s, v t = F (γ t).val from hv
  have hn (s) : (G s (γ s).val).det ≠ 0 := by rw [←(hg s).self_of_nhds]; exact hh s
  have same (s : I) (H : ℂ → Mat 2) (hl : ∀ᶠ z in 𝓝 (γ s).val, LinearAt A H z)
      (he : H (γ s).val = v s) : row (G s) =ᶠ[𝓝 (γ s).val] row H :=
    (linear_eq_germ (ha _ (γ s).property) (hG s) hl ((hg s).self_of_nhds.symm.trans he.symm)).mono
      fun _ e => congrArg (fun M : Mat 2 => M 1) e
  refine ⟨fun s => row (G s),fun s => ⟨analytic_row (analytic_of_linear (hG s)),row_ne_zero (hn s)⟩,?_,?_,?_⟩
  · intro s
    have ht := (continuous_subtype_val.comp γ.continuous).tendsto s
    filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (hG s)),hg s] with t h e
    exact Agrees.of_eq (same t (G s) h e.symm).symm
  · have h := same 0 U
    rw [γ.source] at h
    exact h hu h₀.symm
  have h := same 1 (fun t => U t * returnMatrix A γ (U x.val))
  rw [γ.target] at h
  apply h (hu.mono fun _ h => (h.mul_const _).congr_deriv (mul_assoc ..))
  rw [returnMatrix_eq (fun s => ha _ (γ s).property) hv h₀,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]

end
end ZilberPink.ProjectiveBranches
