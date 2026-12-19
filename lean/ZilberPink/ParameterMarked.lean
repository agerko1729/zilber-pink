import ZilberPink.CharacterFamily
import ZilberPink.ParameterEquation
import ZilberPink.ParameterRadius

/-!
# From bounded plane equations to marked height
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Cutoff
namespace Equation

def HasBounded (P : Finset ℂ) (d : ℕ) (H : ℝ) (z y : ℂ) : Prop :=
  ∃ p : Polynomial (Polynomial ℂ), Bounded P d H p ∧ Polynomial.eval₂ (Polynomial.evalRingHom z) y p = 0

/-- Include the marked point in the size and gap tests. -/
structure Marked (P : Finset ℂ) (d : ℕ) (H : ℝ) (z : ℂ) (X : Plane) : Prop where
  size : ∀ y ∈ insert X.w.val X.P, HasBounded P d H z y
  gap : ∀ y ∈ insert X.w.val X.P, ∀ v ∈ insert X.w.val X.P, y ≠ v → HasBounded P d H z (y-v)⁻¹

def heightCost (n d : ℕ) (t H : ℝ) := 2*(H+(d:ℝ)*(1+t+radiusCost n))

variable {P : Finset ℂ} {w : punctured P} {t : ℝ} (W : PuncturedLine (puncturedCover P w) P (point w) t)
    {d : ℕ} {H K : ℝ} (hH : 0 ≤ H) (hK : heightCost P.card d t H ≤ K) {z : ℂ} {X : Plane}

include hH hK W in
theorem Marked.scale (h : Marked P d H z X) (hn : X.P.Nonempty) {L : ℝ} (hL : 0 ≤ L)
    (hz : z ∈ insert w.val (depthRegion P W.cuspScale.ε W.cuspScale.R L)) :
    PuncturedLine X.cover X.P (point X.w) (K*(1+L)) := by
  have ht := W.scale
  have hr := radiusCost_nonneg P.card
  have hk : 2*(d:ℝ) ≤ K := by
    unfold heightCost at hK
    nlinarith only [hK,hH,ht,hr,Nat.cast_nonneg (α := ℝ) d]
  have hk' : 0 ≤ K := (by positivity : 0 ≤ 2*(d:ℝ)).trans hk
  obtain ⟨h₁,h₂⟩ := region_bounds W hL hz
  have hy (y : ℂ) (hh : HasBounded P d H z y) : ‖y‖ ≤ Real.exp (K*(1+L)) := by
    obtain ⟨p,hp,he⟩ := hh
    refine (hp.estimate hH (by positivity) h₁ h₂ he).trans (Real.exp_le_exp.mpr ?_)
    unfold heightCost at hK
    linarith only [hK,mul_le_mul_of_nonneg_right hk hL]
  refine punctured_line X.P X.w hn (by positivity) (fun y hh => hy y (h.size y hh)) ?_
  intro y hh v hv he
  have hs := hy _ (h.gap y hh v hv he)
  rw [norm_inv] at hs
  rw [Real.exp_neg,dist_eq_norm]
  exact (inv_le_comm₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he)) (Real.exp_pos _)).mp hs

end Equation

end
end ZilberPink.Energy.Characters
