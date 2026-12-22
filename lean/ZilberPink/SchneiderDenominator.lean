import ZilberPink.SchneiderPole
import ZilberPink.RatioLogPerturb

/-! Removing a finite list of double poles with one polynomial denominator. -/

namespace ZilberPink.Schneider

open Filter RatioLog
open scoped Topology
noncomputable section

def denominator (s : Finset ℂ) (z : ℂ) := ∏ a ∈ s, (z-a)^2

theorem analytic_denominator (s : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (denominator s) z :=
  Finset.analyticAt_fun_prod _ fun _ _ => (analyticAt_id.sub analyticAt_const).pow 2

theorem denominator_le {s : Finset ℂ} {z : ℂ} {k : ℕ} (h : ∀ a ∈ s, ‖z-a‖ ≤ b k) :
    ‖denominator s z‖ ≤ b (k*(2*s.card)) := by
  simp only [denominator,norm_prod,norm_pow,b_mul]
  rw [pow_mul,← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by positivity) fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) _

theorem denominator_ge {s : Finset ℂ} {z : ℂ} {k : ℕ} (h : ∀ a ∈ s, (b k)⁻¹ ≤ ‖z-a‖) :
    (b (k*(2*s.card)))⁻¹ ≤ ‖denominator s z‖ := by
  simp only [denominator,norm_prod,norm_pow,b_mul]
  rw [← inv_pow,pow_mul,← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun i hi =>
    pow_le_pow_left₀ (inv_nonneg.mpr (b_pos k).le) (h i hi) _

namespace Scaled

variable (D : Scaled) {s : Finset ℂ} {z a : ℂ}

def numerator (s : Finset ℂ) (z : ℂ) :=
  if z ∈ s then D.w^2 * denominator (s.erase z) z else D.xFn z * denominator s z

theorem numerator_pole (ha : a ∈ s) (hl : a ∈ D.L.lattice) (hz : z ∉ s.erase a) :
    D.numerator s z = D.pole a z * denominator (s.erase a) z := by
  by_cases he : z = a
  · simp [numerator,he,ha,D.pole_self]
  have hn : z ∉ s := fun h => hz (Finset.mem_erase.mpr ⟨he,h⟩)
  rw [numerator,if_neg hn,D.pole_eq hl he,
    show denominator s z = (z-a)^2 * denominator (s.erase a) z from (Finset.mul_prod_erase _ _ ha).symm]
  ring

theorem analytic_numerator (hs : ∀ a ∈ s, a ∈ D.L.lattice) (h : z ∈ D.L.lattice → z ∈ s) :
    AnalyticAt ℂ (D.numerator s) z := by
  by_cases hz : z ∈ s
  · refine ((D.pole_analytic z).mul (analytic_denominator (s.erase z) z)).congr ?_
    filter_upwards [(s.erase z).finite_toSet.isClosed.isOpen_compl.eventually_mem (Finset.notMem_erase z s)] with t ht
    exact (D.numerator_pole hz (hs _ hz) ht).symm
  refine ((D.x_analytic (mt h hz)).mul (analytic_denominator s z)).congr ?_
  filter_upwards [s.finite_toSet.isClosed.isOpen_compl.eventually_mem hz] with t ht
  exact (if_neg ht).symm

end Scaled

namespace Curve

variable (D : Curve) {s : Finset ℂ} {z a : ℂ}

def numerator (s : Finset ℂ) (z : ℂ) :=
  if z ∈ s then D.w^2 * denominator (s.erase z) z else D.xFn z * denominator s z

theorem numerator_pole (ha : a ∈ s) (hl : a ∈ D.L.lattice) (hz : z ∉ s.erase a) :
    D.numerator s z = D.pole a z * denominator (s.erase a) z :=
  D.scaled.numerator_pole ha hl hz

theorem analytic_numerator (hs : ∀ a ∈ s, a ∈ D.L.lattice) (h : z ∈ D.L.lattice → z ∈ s) :
    AnalyticAt ℂ (D.numerator s) z :=
  D.scaled.analytic_numerator hs h

end Curve
end
end ZilberPink.Schneider
