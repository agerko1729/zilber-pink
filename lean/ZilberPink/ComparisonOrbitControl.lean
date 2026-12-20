import ZilberPink.ComparisonOrbitIndex
import ZilberPink.IsogenyHeightPlan

/-!
# The only remaining matches at an arithmetic base point

The determinant test can discard CM factors, pairs with equal
invariants and pairs with either invariant transcendental.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM UpperCharts Factors
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {I : Type} (U : I → UpperCharts M)

def AlgebraicMatches (x : X) (b : ℕ) : Prop :=
  ∀ i j, IsAlgebraic ℚ ((U i).jValue x) → IsAlgebraic ℚ ((U j).jValue x) →
    (U i).jValue x ≠ (U j).jValue x → ¬QuadraticSlope ((U i).value x x) →
    Related ((U i).value x x) ((U j).value x x) → BoundedMatch ((U i).value x x) ((U j).value x x) b

private theorem match_eq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (he : Delta.J z + 768 = Delta.J w + 768) :
    BoundedMatch z w 1 := by
  obtain ⟨g,hg⟩ := (Delta.J_eq_iff hw hz).mp (add_right_cancel he).symm
  exact ⟨1,zero_lt_one,le_rfl,g,g.property,(div_eq_iff (row_ne (g.property.symm ▸ zero_lt_one) hz)).mp hg⟩

variable [Finite I] [IrreducibleSpace X]

theorem control_of_algebraic_matches (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, 0 < N ∧ ∀ (x : X), Chow.DefinedOverAlgebraics M.chow {x} →
      ∀ b, AlgebraicMatches U x b → Control (fun i => (U i).value x x) (max b (pointBudget M x ^ N)) := by
  choose a ha using fun i => discriminant_of_upperCharts (U i) hs hM
  choose c hc using fun ij : I × I => trans_match hM ((U ij.1).isClosed_jValue_graph hs) ((U ij.2).isClosed_jValue_graph hs)
  obtain ⟨d,hd⟩ := Finite.exists_le a
  obtain ⟨k,hk⟩ := Finite.exists_le c
  let N := d+k+1
  have hn : 0 < N := by unfold N; omega
  refine ⟨N,hn,fun x hx b hb => ?_⟩
  have hp (i) := (U i).pos x x ((U i).covers x)
  have h₂ := two_le_pointBudget M x
  have he : N ≤ max b (pointBudget M x ^ N) :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h₂ _)).trans (le_max_right ..)
  refine ⟨fun i hi => ?_,fun i j hi hr => ?_⟩
  · obtain ⟨m,_,hm⟩ := exists_primitivePoints (hp i) hi
    have hl : a i ≤ N := (hd i).trans (by unfold N; omega)
    exact ⟨m,((ha i x hx hm rfl).trans (Nat.pow_le_pow_right (by omega) hl)).trans (le_max_right ..),
      primitivePoints_subset _ hm⟩
  by_cases hj : (U i).jValue x = (U j).jValue x
  · exact (match_eq (hp i) (hp j) hj).mono (hn.trans_le he)
  by_cases ht : IsAlgebraic ℚ ((U i).jValue x) ∧ IsAlgebraic ℚ ((U j).jValue x)
  · exact (hb i j ht.1 ht.2 hj hi hr).mono (le_max_left ..)
  have hl : c (i,j) ≤ N := (hk _).trans (by unfold N; omega)
  exact (hc (i,j) x hx (not_and_or.mp ht) (hp i) (hp j) rfl rfl hr).mono (hl.trans he)

end
end ZilberPink.Legendre.IsogenyHeight
