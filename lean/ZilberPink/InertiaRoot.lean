import ZilberPink.InertiaBlow
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Conjugating a generically simple analytic root

At a multiple root remove the constant coefficient of the branch.
The order of the derivative in the value variable drops by one.
Only polynomial identities are transported through the field automorphism.
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

namespace Equation

variable (σ : ℂ ≃+* ℂ) {p : Equation} {b : ℂ} {f : ℂ → ℂ}

private theorem transfer_order (n : ℕ) {v : ℂ → ℂ} (hv : AnalyticAt ℂ v b) (hv₀ : v b ≠ 0)
    (hf : AnalyticAt ℂ f b) (he : ∀ᶠ t in 𝓝 b, atPair p t (f t) = 0)
    (hd : ∀ᶠ t in 𝓝 b, atPair p.derivative t (f t) = (t-b)^n*v t) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (σ b) ∧ g (σ b) = σ (f b) ∧
      ∀ᶠ t in 𝓝 (σ b), atPair (twist p σ) t (g t) = 0 := by
  induction n generalizing p f with
  | zero =>
    apply simple
    · rw [atPair_twist,he.self_of_nhds,map_zero]
    change atPair (p.map _).derivative _ _ ≠ 0
    rw [derivative_map,← twist,atPair_twist,hd.self_of_nhds,pow_zero,one_mul]
    exact (map_ne_zero σ).mpr hv₀
  | succ n ih =>
    let h := dslope f b
    have hh : AnalyticAt ℂ h b := by
      obtain ⟨s,hs⟩ := hf
      exact ⟨_,hs.has_fpower_series_dslope_fslope⟩
    have hx (t) : f b + (t-b)*h t = f t := by
      change f b + (t-b) • dslope f b t = f t
      rw [sub_smul_dslope,add_sub_cancel]
    have hd₀ : atPair p.derivative b (f b) = 0 := by simpa using hd.self_of_nhds
    obtain ⟨q,hq,hq',hq₀⟩ := remove hh (he.mono fun t ht => by rw [hx,ht]) hd₀
    have hq₁ : ∀ᶠ t in 𝓝 b, atPair q.derivative t (h t) = (t-b)^n*v t := by
      refine cancel_germ (analytic_graph _ hh).continuousAt
        (((continuousAt_id.sub continuousAt_const).pow n).mul hv.continuousAt) ?_
      filter_upwards [hd] with t ht
      rw [← hq',hx,ht,pow_succ',mul_assoc]
    obtain ⟨g,hg,_,hg'⟩ := ih hh hq₀ hq₁
    refine ⟨fun t => σ (f b) + (t-σ b)*g t,
      analyticAt_const.fun_add ((analyticAt_id.fun_sub analyticAt_const).fun_mul hg),by simp,?_⟩
    have hqσ (t w : ℂ) : atPair (twist p σ) t (σ (f b) + (t-σ b)*w) =
        (t-σ b)^2 * atPair (twist q σ) t w := by
      obtain ⟨z,rfl⟩ := σ.surjective t
      obtain ⟨y,rfl⟩ := σ.surjective w
      rw [← map_sub,← map_mul,← map_add,atPair_twist,atPair_twist,hq,map_mul,map_pow]
    exact hg'.mono fun t ht => by rw [hqσ,ht,mul_zero]

theorem exists_twisted_root (hf : AnalyticAt ℂ f b)
    (he : ∀ᶠ t in 𝓝 b, atPair p t (f t) = 0)
    (hd : ∃ᶠ t in 𝓝 b, atPair p.derivative t (f t) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (σ b) ∧ g (σ b) = σ (f b) ∧
      ∀ᶠ t in 𝓝 (σ b), atPair (twist p σ) t (g t) = 0 := by
  obtain ⟨n,v,hv,hv₀,h⟩ := (analytic_graph p.derivative hf).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (fun hn => (hd.and_eventually hn).exists.elim fun _ h => h.1 h.2)
  exact transfer_order σ n hv hv₀ hf he h

end Equation

end
end ZilberPink.RiemannCover.Inertia
