import ZilberPink.DiskGaugePair
import ZilberPink.PlaneVariationMatrix
import ZilberPink.GaugeLineFamily

/-!
# Analytic continuation of the filtration and bracket identities
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open DiskFlow Metric
variable {x z : ℂ} {M N : Mat r} {S : Set ℂ}

theorem RationalInParameter.analytic (h : RationalInParameter P A) (i) (hz : z ∉ P) :
    AnalyticAt ℂ (A i) z := by
  obtain ⟨n,q,hq⟩ := h i
  apply PlaneVariation.analytic_entries
  intro j k
  have hd : AnalyticAt ℂ (fun t => (q j k).eval t) z := by
    simp_rw [Polynomial.eval_eq_sum_range]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (analyticAt_id.pow l)
  refine (hd.div ((analyticAt_poles P z).pow n) (pow_ne_zero n ((poles_ne_zero P z).mpr hz))).congr ?_
  filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
  exact (hq w hw j k).symm

theorem analytic_entry (h : AnalyticAt ℂ F z) (i j : Fin r) :
    AnalyticAt ℂ (fun w => F w i j) z :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp h

theorem analytic_action (h : AnalyticAt ℂ F z) {u : ℂ → Vec r} (hu : AnalyticAt ℂ u z) :
    AnalyticAt ℂ (fun w => (F w).mulVec (u w)) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℂ (fun w => ∑ j, F w i j * u w j) z
  exact Finset.analyticAt_fun_sum _ fun j _ => (analytic_entry h i j).mul (analyticAt_pi_iff.mp hu j)

theorem analytic_bracket (h : ∀ i, AnalyticAt ℂ (A i) z) {u v : ℂ → Vec r}
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => bracket A w (u w) (v w)) z :=
  Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_pi_iff.mp hu i).smul (analytic_action (h (some i)) hv)

variable (hc : IsPreconnected S) (hx : x ∈ S)
    (ha : ∀ z ∈ S, ∀ i, AnalyticAt ℂ (A i) z) (hb : ∀ z ∈ S, ∀ i, AnalyticAt ℂ (B i) z)
    (hf : AnalyticOnNhd ℂ F S)
include hc hx ha hb hf

theorem continue_respects (h : ∀ᶠ t in 𝓝 x, Respects a A B t (F t)) (hz : z ∈ S) :
    Respects a A B z (F z) := by
  constructor
  · intro i j hij
    have he : AnalyticOnNhd ℂ (fun t => F t i j) S := fun t ht => analytic_entry (hf t ht) i j
    exact he.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx
      (h.mono fun _ ht => ht.1 i j hij) hz
  intro u v
  have he : AnalyticOnNhd ℂ (fun t => (F t).mulVec (bracket A t u v)) S := fun t ht =>
    analytic_action (hf t ht) (analytic_bracket (ha t ht) analyticAt_const analyticAt_const)
  have he' : AnalyticOnNhd ℂ (fun t => bracket B t ((F t).mulVec u) ((F t).mulVec v)) S :=
    fun t ht => analytic_bracket (hb t ht) (analytic_action (hf t ht) analyticAt_const)
      (analytic_action (hf t ht) analyticAt_const)
  exact he.eqOn_of_preconnected_of_eventuallyEq he' hc hx (h.mono fun _ ht => ht.2 u v) hz

theorem continue_agreement (hg : AnalyticOnNhd ℂ G S) (h : ∀ᶠ t in 𝓝 x, Agreement a A B t (F t) (G t))
    (hz : z ∈ S) : Agreement a A B z (F z) (G z) := by
  have hl : AnalyticOnNhd ℂ (fun t => G t * F t) S := fun t ht => (hg t ht).fun_mul (hf t ht)
  have hr : AnalyticOnNhd ℂ (fun t => F t * G t) S := fun t ht => (hf t ht).fun_mul (hg t ht)
  exact ⟨hl.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx (h.mono fun _ k => k.left) hz,
    hr.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx (h.mono fun _ k => k.right) hz,
    continue_respects hc hx ha hb hf (h.mono fun _ k => k.forward) hz,
    continue_respects hc hx hb ha hg (h.mono fun _ k => k.backward) hz⟩

end FilteredLine
end
end ZilberPink.Fuchsian
