import ZilberPink.ConjugateBelyiLogs
import ZilberPink.GaugeLineMeromorphic
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Logarithmic frames under meromorphic substitutions

At a pole of the substitution, pull back the frame at infinity.
A locally constant substitution gives the zero equation.
-/

namespace ZilberPink.Fuchsian

open Function Matrix Coordinates Filter Set BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P Q : Finset ℂ} {f g : ℂ → ℂ} {p : ℂ} {A : ℂ → Mat r}

private theorem congr_pull (he : f =ᶠ[𝓝[≠] p] g) :
    pull f A =ᶠ[𝓝[≠] p] pull g A := by
  filter_upwards [he,he.nhdsNE_deriv] with z hz hd
  rw [pull,pull,hz,hd]

private theorem local_constant_pull {c : ℂ} (he : f =ᶠ[𝓝[≠] p] fun _ => c) :
    LogFrameAt (pull f A) p := by
  have hh : pull (fun _ => c) A = fun _ => 0 := by funext z;simp [pull]
  have h : LogFrameAt (pull (fun _ => c) A) p := by rw [hh];exact .of_analytic analyticAt_const
  exact h.congr_off (congr_pull he.symm)

private theorem reciprocal_pull (hg : AnalyticAt ℂ g p) (h₀ : g p = 0) (h : LogFrameAt (atInfinity A) 0) :
    LogFrameAt (pull (fun z => (g z)⁻¹) A) p := by
  rcases hg.eventually_eq_or_eventually_ne (analyticAt_const (v:=g p)) with hc|hn
  · exact local_constant_pull ((hc.filter_mono nhdsWithin_le_nhds).mono fun _ he => congrArg Inv.inv he)
  have hh : LogFrameAt (atInfinity A) (g p) := h₀.symm ▸ h
  apply (hh.ramified hg hn).congr_off
  filter_upwards [hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,hn] with z hz he
  have hne : g z ≠ 0 := h₀ ▸ he
  have hd : deriv (fun t => (g t)⁻¹) z = -(g z ^ 2)⁻¹ * deriv g z :=
    ((hasDerivAt_inv hne).comp z hz.differentiableAt.hasDerivAt).deriv
  rw [pull,pull,atInfinity,hd,smul_smul,mul_comm]

theorem LogarithmicEnds.meromorphic_substitution (h : LogarithmicEnds Q A)
    (ha : AnalyticOnNhd ℂ A (punctured Q)) (hf : MeromorphicAt f p) : LogFrameAt (pull f A) p := by
  let g := toMeromorphicNFAt f p
  have hg : MeromorphicNFAt g p := meromorphicNFAt_toMeromorphicNFAt
  have he : g =ᶠ[𝓝[≠] p] f := hf.eq_nhdsNE_toMeromorphicNFAt.symm
  suffices ht : LogFrameAt (pull g A) p from ht.congr_off (congr_pull he)
  rcases meromorphicNFAt_iff_analyticAt_or.mp hg with ht|⟨_,hn,h₀⟩
  · rcases ht.eventually_eq_or_eventually_ne (analyticAt_const (v:=g p)) with hc|hne
    · exact local_constant_pull (hc.filter_mono nhdsWithin_le_nhds)
    have hs : LogFrameAt A (g p) := by
      by_cases hm : g p ∈ Q
      · exact h.finite _ hm
      exact .of_analytic (ha _ hm)
    exact hs.ramified ht hne
  have hi : AnalyticAt ℂ (g⁻¹) p := by
    apply hg.inv.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_inv]
    lift meromorphicOrderAt g p to ℤ using ne_top_of_lt hn with k hk
    exact_mod_cast neg_nonneg.mpr (show k ≤ 0 by exact_mod_cast hn.le)
  have hj : g⁻¹ p = 0 := by rw [Pi.inv_apply,h₀,_root_.inv_zero]
  simpa only [Pi.inv_apply,inv_inv] using reciprocal_pull hi hj h.infinite

theorem LogarithmicEnds.meromorphic_pull (h : LogarithmicEnds Q A)
    (ha : AnalyticOnNhd ℂ A (punctured Q)) (hf : AnalyticOnNhd ℂ f (punctured P))
    (hm : ∀ p ∈ P, MeromorphicAt f p) (hi : MeromorphicAt (fun z => f z⁻¹) 0) :
    LogarithmicEnds P (pull f A) := by
  refine ⟨fun p hp => h.meromorphic_substitution ha (hm p hp),?_⟩
  apply (h.meromorphic_substitution ha hi).congr_off
  filter_upwards [eventually_off_inv P,self_mem_nhdsWithin] with z hz hn
  have hd : deriv (fun t : ℂ => f t⁻¹) z = deriv f z⁻¹ * -(z ^ 2)⁻¹ :=
    ((hf _ hz).differentiableAt.hasDerivAt.comp z (hasDerivAt_inv hn)).deriv
  rw [atInfinity,pull,pull,hd,smul_smul,mul_comm]

end
end ZilberPink.Fuchsian
