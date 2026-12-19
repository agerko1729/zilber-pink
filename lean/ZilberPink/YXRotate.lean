import ZilberPink.YXBounds

/-!
# Choosing a uniform orientation for a prescribed base point
-/

namespace ZilberPink.Energy.Cut

noncomputable def margin (q : ℕ) (h : ℝ) : ℝ := h / (32 * ((q : ℝ) + 2) ^ 2)

theorem margin_pos (q : ℕ) {h : ℝ} (hh : 0 < h) : 0 < margin q h := by
  unfold margin
  positivity

theorem exists_bounds (P : Finset ℂ) (p : ℂ) (hn : P.Nonempty) (hp : p ∉ P)
    {R h : ℝ} (hh : 0 < h) (hR : ∀ z ∈ insert p P, ‖z‖ ≤ R)
    (hg : ∀ z ∈ insert p P, ∀ w ∈ insert p P, z ≠ w → h ≤ dist z w) :
    ∃ A, Bounds P p (R + margin P.card h) (margin P.card h) A := by
  obtain ⟨a, ha, hk⟩ := exists_separating_rotation (insert p P) hh hg
  let A : Axis := ⟨a, ha⟩
  have hpos := margin_pos P.card hh
  have hd : h / (16 * (((insert p P).card : ℝ) + 1) ^ 2) = 2 * margin P.card h := by
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, margin, add_assoc,
      one_add_one_eq_two]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hd] at hk
  have hq {q : ℂ} (hq' : q ∈ P) : q ∈ insert p P := Finset.mem_insert_of_mem hq'
  have hp' := Finset.mem_insert_self p P
  refine ⟨A, hn, hpos, (hR _ hp').trans (le_add_of_nonneg_right hpos.le),
    fun q he => by gcongr; exact hR q (hq he), fun q he => ?_,
    fun q he t ht hqt => hk q (hq he) t (hq ht) hqt⟩
  exact (le_mul_of_one_le_left hpos.le one_le_two).trans (hk p hp' q (hq he) fun h => hp (h.symm ▸ he))

end ZilberPink.Energy.Cut
