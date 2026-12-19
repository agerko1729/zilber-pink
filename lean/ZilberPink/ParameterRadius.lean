import ZilberPink.EnergyPathDepth
import ZilberPink.YPTrace

/-!
# An explicit height on the parameter truncation
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Cutoff
namespace Equation

def radiusCost (n : ℕ) : ℝ := 64*((n:ℝ)+2)^2

variable {P : Finset ℂ} {w : punctured P} {t : ℝ}
    (W : PuncturedLine (puncturedCover P w) P (point w) t)

private theorem cost_large (n : ℕ) : 8 ≤ radiusCost n := by
  unfold radiusCost
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

theorem radiusCost_nonneg (n : ℕ) : 0 ≤ radiusCost n := le_trans (by norm_num) (cost_large n)

theorem radius_bounds :
    W.cuspScale.R ≤ Real.exp (t+radiusCost P.card) ∧
      Real.exp (-(t+radiusCost P.card)) ≤ W.cuspScale.ε := by
  let c := radiusCost P.card
  have h : 8 ≤ c := cost_large _
  have hp : 0 < c := by linarith only [h]
  have hc := Real.add_one_le_exp c
  have he : gapScale P.card t = 2*Real.exp (-t)/c := by
    unfold gapScale margin c radiusCost
    field_simp
    ring
  have hh : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith only [W.scale])
  have hg : gapScale P.card t ≤ Real.exp t := by
    rw [he,div_le_iff₀ hp]
    nlinarith only [hh,h,Real.exp_pos t]
  constructor
  · change 4 * (Real.exp t + gapScale P.card t) ≤ Real.exp (t+c)
    rw [Real.exp_add]
    nlinarith only [hg,h,hc,Real.exp_pos t]
  · change Real.exp (-(t+c)) ≤ gapScale P.card t / 2
    rw [he,show -(t+c) = -t-c by ring,Real.exp_sub,show 2*Real.exp (-t)/c/2 = Real.exp (-t)/c by ring]
    gcongr
    linarith only [hc]

theorem region_bounds {L : ℝ} (hL : 0 ≤ L) {z : ℂ}
    (hz : z ∈ insert w.val (depthRegion P W.cuspScale.ε W.cuspScale.R L)) :
    let A := t+radiusCost P.card+L
    ‖z‖ ≤ Real.exp A ∧ ∀ a ∈ P, Real.exp (-A) ≤ dist z a := by
  intro A
  have ht : t ≤ A := by unfold A; linarith only [hL,cost_large P.card]
  rcases hz with h|h
  · subst z
    refine ⟨(W.size _ (Finset.mem_insert_self _ _)).trans (Real.exp_le_exp.mpr ht),fun a ha => ?_⟩
    exact (Real.exp_le_exp.mpr (neg_le_neg ht)).trans (W.gap _ (Finset.mem_insert_self _ _) _
      (Finset.mem_insert_of_mem ha) (show w.val ≠ a from fun he => w.property (he.symm ▸ ha)))
  obtain ⟨h₁,h₂⟩ := mem_truncated.mp h
  obtain ⟨hg,hr⟩ := radius_bounds W
  unfold A
  rw [Real.exp_add,neg_add_rev,Real.exp_add (-L),mul_comm (Real.exp (-L))]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hg (by positivity)),
    fun a ha => (mul_le_mul_of_nonneg_right hr (by positivity)).trans (h₂ a ha)⟩

end Equation

end
end ZilberPink.Energy.Characters
