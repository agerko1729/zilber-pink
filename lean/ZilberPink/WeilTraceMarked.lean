import ZilberPink.WeilTracePrecision
import ZilberPink.CharacterPrescribedMark

/-!
# Arithmetic curves with a prescribed mark

The initial trace may come from a varying system on a nearby
marked line. The hypothesis on the reduced character concerns
the family with its actual prescribed section.
-/

namespace ZilberPink.Energy.Characters.Equation

open Coordinates AffineLine Separation Set Filter
open scoped Topology
noncomputable section

theorem eventually_fixed_marked_of_nearHodge {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (s : ℕ)
      (L : S.Labels b s) (D : Family (S.Curve b) q)
      (c : (D.sheets ℤ).Total) (T : Finset ℂ),
      L.MarkedSubset D → c.label ∈ (D.X c.proj).nearHodge r →
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val →
      D.stabilizer (D.reduced (u i) c) = ⊤ → D.stabilizer c = ⊤ := by
  obtain ⟨C,_,h⟩ := Family.exists_nearHodge_precision r
  obtain ⟨N,hN⟩ := exists_nat_gt C
  have hl := (subpower_const hu N).mul ((subpower_budget q r n hu hk).pow 232)
  filter_upwards [hl 1] with i hi P S b s L D c T hL he hp hn hT ht hs hx hf
  let π := S.toLine b
  let hc := (S.component b).1
  obtain ⟨hcard,hv⟩ := deleted_bound hp ht
  have ha : P.card ≤ sizeBound n (k i) := (Finset.card_le_card hs).trans (hcard.trans (Nat.add_le_add_right hT _))
  have hz : ∀ z ∈ insert (π c.proj).val P, Clearing (branchCost (k i)) (branchCost (k i)) z := by
    intro z hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · have hh : k i ≤ branchCost (k i) := by unfold branchCost; omega
      exact hx.mono hh hh
    exact hv z (hs hh)
  let W := marked_parameter hn hz
  obtain ⟨hrf,hrc⟩ := (S.component b).2 (π c.proj)
  have hd := hrc.trans (S.order_le fun j => (hp j).1)
  obtain ⟨hK,hB⟩ := sufficient (q := q) (r := r) (E := 0) ha hd (by positivity) (by simp)
  obtain ⟨H⟩ := D.branches_of_subset hc.continuous L.configuration
    (fun x _ hy => hL x (Finset.mem_insert_of_mem hy)) hq
  have hQ := D.heightBound_of_equations c W hq (show 0 ≤ fieldHeight (k i) by unfold fieldHeight; positivity)
    ((le_add_of_nonneg_right (Nat.cast_nonneg q)).trans hK) (L.marked_of_subset D hL hp)
  have hD := D.degree_of_fixed (D.reduced (u i) c) π hf
  have hm : C*(budget q r n (k i) : ℝ)^232 < u i := by
    rw [pow_one] at hi
    have hv : 0 < budget q r n (k i) := by unfold budget; omega
    refine (mul_lt_mul_of_pos_right hN (show (0:ℝ) < (budget q r n (k i) : ℝ)^232 by positivity)).trans_le ?_
    exact_mod_cast hi
  exact (h D hc H c _ _ W he hrf hD.le
    hB.rank hB.sites hB.removed hB.degree hB.height hQ hm).2.2.1.trans hf

end
end ZilberPink.Energy.Characters.Equation
