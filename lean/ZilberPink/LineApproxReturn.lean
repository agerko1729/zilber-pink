import ZilberPink.LineApproxStrict
import ZilberPink.LineApproxPoint
import ZilberPink.LineApproxLift

/-!
# A fine return on a residue locus of dimension at most one

The degree and the height of the entire lifted
tuple admit a strict saving at the fine scale.
-/

/-!
## Strict degree-times-height savings on a projected disk

This estimate treats projections to zero or one
complex coordinate.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter Metric Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {m : ℕ} {x : ℕ → Vec m}

theorem exists_strict_point (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ) (hl : m ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ e < κ ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ (t : Vec m) (d h : ℕ), t ∈ ball (x a) (fineRadius u κ a) ∧ Locus.ArithmeticCost t d h ∧
        (d:ℝ)*(1+h) ≤ fineScale u e a := by
  let c := Module.finrank ℚ Gaussian.field
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · obtain ⟨e,he,he'⟩ := exists_between (hu.1.trans_lt hk)
    refine ⟨e,he,he',?_⟩
    filter_upwards [(tendsto_fineScale hu.2 he).eventually (eventually_ge_atTop (c:ℝ))] with a ha
    refine ⟨x a,c,0,mem_ball_self (Real.exp_pos _),?_,by simpa using ha⟩
    exact ⟨Gaussian.field,inferInstance,le_rfl,fun i => Fin.elim0 i,le_rfl,fun _ _ _ _ _ i => Fin.elim0 i⟩
  obtain ⟨e,he,he',h⟩ := exists_strict_root hu hm hi hk
  obtain ⟨b,hb,hb'⟩ := exists_between he'
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  refine ⟨b,he.trans hb,hb',?_⟩
  filter_upwards [h,hv.eventually (scale_loss (2*c) hb)] with a h hc
  obtain ⟨f,z,hf,hd,hp,hz,ht⟩ := h
  obtain ⟨d,h,hc',he⟩ := arithmeticCost_root (m:=1) hf hd hz
  refine ⟨_,d,h,?_,hc',he.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans hc)⟩
  rw [mem_ball,dist_comm,dist_eq_norm]
  apply (pi_norm_lt_iff (Real.exp_pos _)).mpr
  intro i
  rw [Subsingleton.elim i 0]
  exact ht

end
end ZilberPink.Precision.LineApprox

/-! ## Residue loci of dimension at most one -/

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
