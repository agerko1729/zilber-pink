import ZilberPink.WeilEnergyIndex
import ZilberPink.CharacterSmallImage
import ZilberPink.CharacterZero

/-!
# Small arithmetic curves through varying Hodge systems

The variation at the marked parameter may change with the precision.
The arithmetic sizes and invariance of the reduced trace suffice. No comparison with a fixed nearby character is
required.
-/

namespace ZilberPink.Energy.Characters.Equation

open Coordinates AffineLine Separation Set Filter
open scoped Topology
noncomputable section

theorem eventually_fixed_of_variation {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total) (T : Finset ℂ)
      (V : Variation (model (L.family.X c.proj).P) r),
      (∀ a, (V.loopMatrices (classicalLine _) (L.family.X c.proj).w a).trace = (c.label a : ℂ)) →
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.family.stabilizer c = ⊤ := by
  obtain ⟨C,_,h⟩ := Family.exists_variation_precision r
  obtain ⟨N,hN⟩ := exists_nat_gt C
  have hl := (subpower_const hu N).mul ((subpower_budget q r n hu hk).pow 232)
  filter_upwards [hl 1,hu.eventually (eventually_ge_atTop (2*r))] with i hi hir P S b L c T V he hp hn hT ht hs hx hf
  rcases (show 0 ≤ V.data.p (whole (Space (L.family.X c.proj).P)) from Int.natCast_nonneg _).eq_or_lt with hz | hV
  · exact (L.family.stabilizer_of_zero c _ V hz.symm he (hir.trans_lt Nat.lt_two_pow_self)).2.trans hf
  let D := L.family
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
  have hQ := L.configuration.height hc.continuous c W hq (show 0 ≤ fieldHeight (k i) by unfold fieldHeight; positivity)
    hK (L.data hp)
  have hD := D.degree_of_fixed (D.reduced (u i) c) π hf
  have hm : C*(budget q r n (k i) : ℝ)^232 < u i := by
    rw [pow_one] at hi
    have hv : 0 < budget q r n (k i) := by unfold budget; omega
    refine (mul_lt_mul_of_pos_right hN (show (0:ℝ) < (budget q r n (k i) : ℝ)^232 by positivity)).trans_le ?_
    exact_mod_cast hi
  exact (h D hc (L.branches hq) c _ _ W V hV he hrf hD.le
    hB.rank hB.sites hB.removed hB.degree hB.height hQ hm).2.2.1.trans hf

end
end ZilberPink.Energy.Characters.Equation
