import ZilberPink.AASBounds
import ZilberPink.AAPProjection

/-!
# A gap criterion using independent coordinates

If the number of independent coordinates modulo negligible
values reaches the exact affine dimension, the tuple has gap.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial Separation

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {z : ℕ → Vec n}

theorem gap_of_independent (N : MaximalSystem L u z) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => z a i)) (j : Fin (dimension N.s) ↪ Fin n)
    (hj : IndependentResidue L u g (fun a => z a ∘ j)) : Gap L u g z := by
  intro q hq he
  by_contra hn
  have hn' := Ultrafilter.eventually_not.mpr hn
  obtain ⟨f,hf,hr⟩ := N.exists_low_relation hu.2 j q hq
  obtain ⟨M,hM,hc⟩ := hj.specialize_bounds hu (fun i => hm (j i)) hf
  have hp := hj.specialize_ne hf (hr.mono fun _ h => h.1)
  have hB : Moderate L u g (fun a => ((M a * M a + 1 : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one] using
      (hM.mul hu hM).add hu (moderate_one L u g)
  apply (not_negligible_iff_inv hu).mpr ⟨hn',?_⟩ he
  apply hB.of_norm_le
  filter_upwards [hn',hr,hp] with a hn hr hp
  have hm := (hc a).1
  have ht : (specializeHead (f a) (z a ∘ j)).IsRoot (eval (z a) (q a)) :=
    (eval_eq_eval_mv_eval' _ _ _).symm.trans (hr.2 _ (N.chart a).center_mem)
  have hh := (PrimeChart.InBounds.root hp hm (hc a).2 ht).2 hn
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (inv_le_comm₀ (norm_pos_iff.mpr hn) (by positivity)).mpr hh

end ZilberPink.Precision.Locus.MaximalSystem
