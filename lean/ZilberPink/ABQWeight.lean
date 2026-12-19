import ZilberPink.ABEJets
import ZilberPink.ABFGerm

/-!
# Graded weight and the identity row

Vanishing orders are truncated at n. The last grade
includes every vector vanishing to order at least n.
The identity row vanishes at all positive steps.
-/

namespace ZilberPink.Coordinates.Jets

open Module Filter
open scoped Topology
noncomputable section

variable {d : ℕ} {Q : Type} [AddCommGroup Q] [Module ℂ Q] (F : Q →ₗ[ℂ] (Vec d → ℂ))

def gradedWeight (n : ℕ) : ℕ :=
  (∑ i ∈ Finset.range n, i*(finrank ℂ (vanishing F i) - finrank ℂ (vanishing F (i+1)))) +
    n * finrank ℂ (vanishing F n)

theorem gradedWeight_eq [FiniteDimensional ℂ Q] (n : ℕ) : gradedWeight F n = weight F n := by
  induction n with
  | zero => simp [gradedWeight,weight]
  | succ n ih =>
    have hm : finrank ℂ (vanishing F (n+1)) ≤ finrank ℂ (vanishing F n) :=
      Submodule.finrank_mono (vanishing_antitone F (Nat.le_add_right n 1))
    have he : n * (finrank ℂ (vanishing F n) - finrank ℂ (vanishing F (n+1))) +
        (n+1) * finrank ℂ (vanishing F (n+1)) = n * finrank ℂ (vanishing F n) + finrank ℂ (vanishing F (n+1)) := by
      rw [add_mul,one_mul,← add_assoc,← mul_add,Nat.sub_add_cancel hm]
    unfold gradedWeight weight at ih ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ,add_assoc,he,← add_assoc,ih]

theorem identity_kills {r l i : ℕ} {G : Set (Mat r)} (hG : RationalGroup G) {φ : Vec d → Mat r}
    (hf : φ 0 ∈ G) (hi : 0 < i) {p : groupPolynomials G l} (hp : p ∈ vanishing (pullback G l φ) i) :
    p.val ⟨1,hG.one_mem⟩ = 0 := by
  obtain ⟨C,hC⟩ := (mem_vanishing.mp hp).bound
  have hz := hC.self_of_nhds
  have he : (φ 0)⁻¹ * φ 0 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hG.det_ne hf))
  rw [pullback_apply _ _ _ _ _ (he.symm ▸ hG.one_mem)] at hz
  simpa only [he,norm_zero,zero_pow hi.ne',mul_zero,norm_le_zero_iff] using hz

end
end ZilberPink.Coordinates.Jets
