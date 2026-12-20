import ZilberPink.PlaneComparisonProfile
import ZilberPink.ADCMeromorphic

/-!
# Power growth for a logarithmic equation with an inhomogeneous term
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

def LocalEquation (p : ℂ) (e : ℕ) (U C F : ℂ → Mat r) : Prop :=
  ∀ᶠ t in 𝓝[≠] p, DifferentiableAt ℂ F t ∧
    (t-p) • deriv F t = (e:ℂ) • F t + U t * F t - F t * U t + C t

theorem LocalEquation.meromorphic (h : LocalEquation p e U C F)
    (hu : AnalyticAt ℂ U p) (hc : AnalyticAt ℂ C p) : MeromorphicAt F p := by
  let G := fun t => (F t, (1:ℂ))
  have hb : LogBoundAt G p := by
    refine ⟨‖(e:ℂ)‖ + 2*(‖U p‖+1) + (‖C p‖+1),?_⟩
    have ht := hu.continuousAt.norm.eventually_lt_const (lt_add_one _)
    have hs := hc.continuousAt.norm.eventually_lt_const (lt_add_one _)
    filter_upwards [h,ht.filter_mono nhdsWithin_le_nhds,hs.filter_mono nhdsWithin_le_nhds] with t hf ha hk
    have hd : HasDerivAt G (deriv F t,0) t := hf.1.hasDerivAt.prodMk (hasDerivAt_const t (1:ℂ))
    have hi : ‖F t‖ ≤ ‖G t‖ := le_max_left _ _
    have hj : 1 ≤ ‖G t‖ := by
      change 1 ≤ max _ ‖(1:ℂ)‖
      rw [norm_one]
      exact le_max_right _ _
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv]
    change ‖t-p‖ * max ‖deriv F t‖ ‖(0:ℂ)‖ ≤ _
    rw [norm_zero,max_eq_left (norm_nonneg _),← norm_smul,hf.2]
    calc
      _ ≤ (‖(e:ℂ) • F t‖ + ‖U t * F t‖) + ‖F t * U t‖ + ‖C t‖ :=
        (norm_add_le _ _).trans (add_le_add_left
          ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ ‖(e:ℂ)‖ * ‖F t‖ + ‖U t‖ * ‖F t‖ + ‖F t‖ * ‖U t‖ + ‖C t‖ := by
        rw [norm_smul]
        gcongr <;> exact norm_mul_le _ _
      _ ≤ ‖(e:ℂ)‖ * ‖G t‖ + (‖U p‖+1)*‖G t‖ + ‖G t‖*(‖U p‖+1) + (‖C p‖+1)*‖G t‖ := by
        have h' := hk.le.trans (le_mul_of_one_le_right (by positivity) hj)
        gcongr
      _ = _ := by ring
  obtain ⟨n,K,hK⟩ := hb.power_bound
  refine PowerBoundAt.meromorphicAt ⟨n,K,?_⟩ (h.mono fun _ ht => ht.1)
  exact hK.mono fun t ht => (mul_le_mul_of_nonneg_left (show ‖F t‖ ≤ ‖G t‖ from le_max_left _ _)
    (by positivity)).trans ht

end Infinitesimal
end
end ZilberPink.Fuchsian
