import ZilberPink.CharacterUnpointed
import ZilberPink.ParameterProjective
import ZilberPink.CharacterPrecision

/-!
# Configuration height without an arithmetic section
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Cutoff Equation
variable {B : Type} [TopologicalSpace B] {P : Finset ℂ} {π : B → punctured P} {q : ℕ}
    {S : B → Finset ℂ} (h : Configuration π q S) (hc : Continuous π)
    (b : ((h.family hc).sheets ℤ).Total) {t : ℝ}
    (W : PuncturedLine (puncturedCover P (π b.proj)) P (PathCover.point (π b.proj)) t)

/-- Only the punctures and their inverse differences require equations. -/
theorem Configuration.height (hq : 0 < q) {d : ℕ} {H K : ℝ} (hH : 0 ≤ H)
    (hk : heightCost P.card d t H + q ≤ K) (hs : ∀ x, DataAt P d H (π x) (S x)) :
    (h.family hc).HeightBound b W K := by
  intro L hL x hx
  let A := t+radiusCost P.card+L
  let F := 2*(H+d*(1+A))
  have ht := W.scale
  have hr := radiusCost_nonneg P.card
  have ha : 0 ≤ A := by unfold A; positivity
  have hf : 0 ≤ F := by unfold F; positivity
  have hq' : (S x).card = q := (h.family hc).card_sites x
  have hn := Finset.card_pos.mp (hq'.symm ▸ hq)
  have hi : F+(S x).card ≤ K*(1+L) := by
    rw [hq']
    unfold heightCost at hk
    have hd : 2*(d:ℝ) ≤ K := by
      nlinarith only [hk,hH,ht,hr,Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) q]
    unfold F A
    linarith only [hk,mul_le_mul_of_nonneg_right hd hL]
  obtain ⟨h₁,h₂⟩ := region_bounds W hL hx
  have hb (y : ℂ) (he : HasHeight P d H (π x) y) : ‖y‖ ≤ Real.exp F := by
    obtain ⟨p,hp,he⟩ := he.bounded hH
    exact hp.estimate hH ha h₁ h₂ he
  refine FreeMark.scale hn hf hi (fun y hy => hb y ((hs x).1 y hy)) ?_
  intro y hy v hv he
  have hv' := hb _ ((hs x).2 y hy v hv he)
  rw [norm_inv] at hv'
  rw [Real.exp_neg,dist_eq_norm]
  exact (inv_le_comm₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he)) (Real.exp_pos _)).mp hv'

end
end ZilberPink.Energy.Characters
