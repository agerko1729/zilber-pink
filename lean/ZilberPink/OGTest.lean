import ZilberPink.OJModule
import Mathlib.Analysis.Analytic.Order

/-!
# Testing an analytic section by its jets

At each order a different section may witness membership
in the jet submodule. Testing against one analytic row
annihilating the moving subspace eliminates these witnesses.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Matrix
open scoped Topology

variable {r h : ℕ} {B : Frame r h} {d f g : ℂ → Fin r → ℂ}

theorem dot_derivative (hd : AnalyticAt ℂ d 0) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) (he : truncate (n + 1) f = truncate (n + 1) g) :
    iteratedDeriv n (fun z => d z ⬝ᵥ f z) 0 = iteratedDeriv n (fun z => d z ⬝ᵥ g z) 0 := by
  have da := analyticAt_pi_iff.mp hd
  have fa := analyticAt_pi_iff.mp hf
  have ga := analyticAt_pi_iff.mp hg
  have hh (i : Fin r) (k : ℕ) (hk : k ≤ n) :
      iteratedDeriv k (fun z => f z i) 0 = iteratedDeriv k (fun z => g z i) 0 := by
    have h' := congrFun he (⟨k, by omega⟩, i)
    exact (div_left_inj' (by exact_mod_cast k.factorial_ne_zero : (k.factorial : ℂ) ≠ 0)).mp h'
  unfold dotProduct
  rw [iteratedDeriv_fun_sum (f := fun i z => d z i * f z i)
      (fun i _ => ((da i).mul (fa i)).contDiffAt),
    iteratedDeriv_fun_sum (f := fun i z => d z i * g z i)
      (fun i _ => ((da i).mul (ga i)).contDiffAt)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_fun_mul (da i).contDiffAt (fa i).contDiffAt,
    iteratedDeriv_fun_mul (da i).contDiffAt (ga i).contDiffAt]
  exact Finset.sum_congr rfl fun k _ => by rw [hh i (n - k) (Nat.sub_le _ _)]

theorem jet_annihilator (hd : AnalyticAt ℂ d 0) (hf : AnalyticAt ℂ f 0)
    (hker : ∀ᶠ z in 𝓝 0, ∀ v ∈ (B z).mulVecLin.range, d z ⬝ᵥ v = 0)
    (hj : ∀ l, truncate l f ∈ jetSpace l B) :
    ∀ᶠ z in 𝓝 0, d z ⬝ᵥ f z = 0 := by
  let t := fun z => d z ⬝ᵥ f z
  have ha : AnalyticAt ℂ t 0 := Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_pi_iff.mp hd i).mul (analyticAt_pi_iff.mp hf i)
  have ht : ∀ n, iteratedDeriv n t 0 = 0 := by
    intro n
    obtain ⟨g, hg, hv, he⟩ := hj (n + 1)
    have h₀ : (fun z => d z ⬝ᵥ g z) =ᶠ[𝓝 0] (fun _ => 0) :=
      (hker.and hv).mono fun z hz => hz.1 _ hz.2
    rw [show iteratedDeriv n t 0 = _ from dot_derivative hd hf hg n he.symm,
      h₀.iteratedDeriv_eq n]
    simp
  have hh : analyticOrderAt t 0 = ⊤ := by
    by_contra hn
    obtain ⟨n, hn⟩ := ENat.exists_nat_gt hn
    exact hn.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun i _ => ht i)
  exact analyticOrderAt_eq_top.mp hh

end ZilberPink.OrbitDescent.Jet
