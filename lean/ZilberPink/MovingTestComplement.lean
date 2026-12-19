import ZilberPink.MovingTestDisjoint
import ZilberPink.MovingTestHorizontal

/-!
# Complementary dimensions on nonpositive graded pieces

Opposition gives an inequality. Comparing opposite weights
by powers of the logarithm lets us telescope these inequalities.
The endpoints agree by purity and the symmetry of the grading.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix Module WeightEstimate Set

noncomputable section

variable {r : ℕ} {N L B : Mat r} (D : Chains N) {a : Fin r → ℤ}
    {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem sum_jump {F G : Submodule ℂ (Vec r)}
    (hf : finrank ℂ F + finrank ℂ G = finrank ℂ (Vec r))
    (hj : ∀ k, D.jump F k + D.jump G (-k) ≤ D.jump ⊤ k) (k : ℤ) :
    D.jump F k + D.jump G (-k) = D.jump ⊤ k := by
  let e := fun k : ℤ => (finrank ℂ ↥(F ⊓ D.level k) : ℤ) -
    finrank ℂ ↥(G ⊓ D.level (-k-1)) - finrank ℂ (D.level k)
  have he (k : ℤ) : e k - e (k-1) = D.jump F k + D.jump G (-k) - D.jump ⊤ k := by
    unfold e Chains.jump
    rw [show -(k-1)-1 = -k by omega,top_inf_eq,top_inf_eq]
    ring
  have hm : Antitone e := by
    apply antitone_int_of_succ_le
    intro n
    have hh := he (n+1)
    rw [add_sub_cancel_right] at hh
    linarith only [hh,hj (n+1)]
  obtain ⟨m,hm'⟩ := D.exists_bottom
  obtain ⟨b,hb⟩ := (finite_range D.grade).bddAbove
  let d := max (m:ℤ) (max b |k|)
  have hd : D.level d = ⊤ := by
    apply top_unique
    intro v _
    refine (D.mem_level _ _).mpr fun s hs => ?_
    exact (hs.not_ge ((hb (mem_range_self s)).trans ((le_max_left ..).trans (le_max_right ..)))).elim
  have hd' : D.level (-d-1) = ⊥ := by
    apply bot_unique
    rw [← hm']
    exact D.level_mono (by have := le_max_left (m:ℤ) (max b |k|); unfold d;omega)
  have hh : e (-d-1) = e d := by
    unfold e
    rw [show -(-d-1)-1 = d by omega,hd,hd']
    rw [inf_bot_eq,inf_bot_eq,inf_top_eq,inf_top_eq,finrank_top,finrank_bot,← hf]
    push_cast
    ring
  have ha : |k| ≤ d := (le_max_right ..).trans (le_max_right ..)
  have h₁ := hm (show -d-1 ≤ k-1 by have := neg_abs_le k;omega)
  have h₂ := hm ((le_abs_self k).trans ha)
  linarith only [h₁,h₂,hh,he k,hj k]

theorem Relations.opposite_jump (h : Relations w a Q B N D.Y) (hl : Leading D a L B)
    (hd : L.det ≠ 0) (ht : ∀ j, MapsTo N.mulVec (step a L j) (step a L (j-1))) (k p : ℤ) :
    D.jump (stepSpace a L p) k + D.jump (stepSpace a L (w+1-p)) (-k) = D.jump ⊤ k := by
  have hh (p q : ℤ) (he : p+q = w+1) (m : ℕ) :
      D.jump (stepSpace a L p) m + D.jump (stepSpace a L q) (-(m:ℤ)) ≤ D.jump ⊤ (-(m:ℤ)) :=
    (add_le_add_left (D.horizontal_jump ht p m) _).trans (h.opposed_jump D hl (by omega))
  apply sum_jump D (finrank_steps hd h.pol p) _ k
  intro i
  rcases le_total 0 i with hi|hi
  · have h' := hh p (w+1-p) (by omega) i.toNat
    rwa [Int.toNat_of_nonneg hi,D.jump_top_neg] at h'
  have h' := hh (w+1-p) p (by omega) (-i).toNat
  rwa [Int.toNat_of_nonneg (neg_nonneg.mpr hi),neg_neg,add_comm] at h'

theorem Relations.negative_jump (h : Relations w a Q B N D.Y) (hl : Leading D a L B)
    (hd : L.det ≠ 0) (ht : ∀ j, MapsTo N.mulVec (step a L j) (step a L (j-1))) {k : ℤ} (hk : k ≤ 0) (p : ℤ) :
    D.jump (stepSpace a L p) k + D.jump (stepSpace a L (w+k+1-p)) k = D.jump ⊤ k := by
  refine le_antisymm (h.opposed_jump D hl (by omega)) ?_
  have h' := D.horizontal_jump ht (w+1-p) (-k).toNat
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr hk),neg_neg,show w+1-p- -k = w+k+1-p by omega] at h'
  rw [← h.opposite_jump D hl hd ht k p]
  exact add_le_add_right h' _

end
end ZilberPink.Coordinates.SplitLimit
