import ZilberPink.LineApproxProjection
import ZilberPink.LineApproxLift

/-!
# A fine return on a residue locus of dimension at most one

The degree and the height of the entire lifted
tuple admit a strict saving at the fine scale.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)


namespace MaximalSystem

variable {j : Fin (dimension N.s) ↪ Fin n} {κ : ℝ}

theorem exists_strict_return (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hF : ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (fineRadius u κ a)))
    (hd : dimension N.s ≤ 1) :
    ∃ (y : ℕ → Vec n) (d h : ℕ → ℕ) (ε : ℝ), N.FineReturn κ j y ∧ 0 < ε ∧
      ∀ᶠ a in (L : Filter ℕ), ArithmeticCost (y a) (d a) (h a) ∧
        (d a:ℝ) * (h a + (u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) := by
  obtain ⟨e,_,he,hh⟩ := LineApprox.exists_strict_point hu (fun i => hm (j i)) hj hκ hd
  obtain ⟨y,d,h,δ,hy,hδ,hb⟩ := N.exists_strict_return_of_projection hu hm hj hκ hF he hh
  have hp := hu.1.trans_lt hκ
  let ε := κ*δ/(1+κ)
  have hε : 0 < ε := div_pos (mul_pos hp hδ) (by linarith)
  have he : κ*(1-δ)+ε = κ*(1-ε) := by
    have hne : 1+κ ≠ 0 := by linarith
    dsimp [ε]
    field_simp
    ring
  refine ⟨y,d,h,ε,hy,hε,?_⟩
  filter_upwards [hb,hu.2.eventually (eventually_ge_atTop 1)] with a hb ha
  have ha' : (1:ℝ) ≤ u a := by exact_mod_cast ha
  refine ⟨hb.1,?_⟩
  calc
    _ ≤ (d a:ℝ)*(1+h a)*(u a:ℝ)^ε := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hh := mul_le_mul_of_nonneg_left (Real.one_le_rpow ha' hε.le) (Nat.cast_nonneg (α:=ℝ) (h a))
      linarith only [hh]
    _ ≤ (fineScale u κ a)^(1-δ)*(u a:ℝ)^ε := mul_le_mul_of_nonneg_right hb.2 (by positivity)
    _ = _ := by
      unfold fineScale
      rw [← Real.rpow_mul (Nat.cast_nonneg _),← Real.rpow_add (zero_lt_one.trans_le ha'),
        he,Real.rpow_mul (Nat.cast_nonneg _)]

end MaximalSystem
end
end ZilberPink.Precision.Locus
