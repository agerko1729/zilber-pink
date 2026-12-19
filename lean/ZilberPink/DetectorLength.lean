import ZilberPink.AATFormats

/-!
# Short Hodge bases give a short integral detecting line
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Tensor

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

/-- Tagged copies are orthogonal for the tensor polarization.
No size bound on the coefficients expressing the old detector is needed. -/
theorem LineDetector.of_pairBound (D : LineDetector (pointGroup w a B))
    (hB : Polarized w a Q B) {H : ℕ}
    (h : ∀ p, PairBound Q (hodgeVectors w a B D.m D.k p) H) :
    ∃ d : LineDetector (pointGroup w a B), d.m = D.m ∧ d.k = D.k + (D.k + D.k) ∧
      (pair d.m d.k Q d.v d.v).re ≤ Fintype.card (Word r D.m D.k) * (H : ℝ)^2 := by
  have hT := torus_le_pointGroup w a B
  obtain ⟨p,hp⟩ := D.exists_homogeneousWeight hB.basis hT
  obtain ⟨n,b,hi,hb,hh,he⟩ := h p
  have hn : n ≤ Fintype.card (Word r D.m D.k) := by
    simpa only [Fintype.card_fin,Module.finrank_pi] using hi.fintype_card_le_finrank
  obtain ⟨d,hm,hk,_,hd⟩ := D.exists_stack_dot hn b (fun j => (hb j).1)
    (fun j l => (norm_le_pi_norm (b j) l).trans (norm_le_pi_norm b j))
    (he ⟨D.integral,D.balanced_of_torus hB hT,hp⟩) (common_scalar_of_hodgeVectors hB.basis hb)
  have hs : pair d.m d.k Q d.v d.v = ∑ i, pair D.m D.k Q (b i) (b i) :=
    hd (Q.map (algebraMap ℚ ℂ))
  refine ⟨d,hm,hk,?_⟩
  rw [hs,Complex.re_sum]
  calc
    _ ≤ ∑ _i : Fin n, (H : ℝ)^2 := Finset.sum_le_sum fun j _ => hh j
    _ = (n : ℝ) * (H : ℝ)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (sq_nonneg _)

end Tensor
end
end ZilberPink.Coordinates
