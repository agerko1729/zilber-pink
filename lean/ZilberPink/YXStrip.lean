import ZilberPink.YXCut

/-!
# Bounded representatives of the strips between cuts

Move to a fixed gap from the nearest projected
puncture, on the same side. At most two candidates
per puncture suffice, including the unbounded strips.
-/

namespace ZilberPink.Energy.Cut.Axis

open Set

variable (A : Axis) {P : Finset ℂ} {ε : ℝ}

def SameStrip (P : Finset ℂ) (u v : ℝ) : Prop :=
  ∀ p ∈ P, (u < A.x p ∧ v < A.x p) ∨ (A.x p < u ∧ A.x p < v)

noncomputable def samples (P : Finset ℂ) (ε : ℝ) : Finset ℝ :=
  P.image (fun p => A.x p - ε) ∪ P.image (fun p => A.x p + ε)

theorem exists_sample (hn : P.Nonempty) (he : 0 < ε)
    (hs : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε ≤ |A.x p - A.x q|)
    {u : ℝ} (hu : ∀ p ∈ P, u ≠ A.x p) :
    ∃ v ∈ A.samples P ε, A.SameStrip P u v ∧ ∀ p ∈ P, ε ≤ |v - A.x p| := by
  classical
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => |u - A.x p|) hn
  let v := if u < A.x p then A.x p - ε else A.x p + ε
  have hh : v ∈ A.samples P ε ∧ |v - A.x p| = ε ∧
      ((u < A.x p ∧ v < A.x p) ∨ (A.x p < u ∧ A.x p < v)) := by
    rcases lt_or_gt_of_ne (hu p hp) with h | h
    · rw [show v = A.x p - ε from if_pos h]
      refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), ?_, .inl ⟨h, by linarith⟩⟩
      rw [abs_of_neg (by linarith)]
      ring
    rw [show v = A.x p + ε from if_neg h.not_gt]
    refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), ?_, .inr ⟨h, by linarith⟩⟩
    rw [add_sub_cancel_left, abs_of_pos he]
  have hb := abs_le.mp hh.2.1.le
  refine ⟨v, hh.1, fun q hq => ?_, fun q hq => ?_⟩
  · by_cases h : p = q
    · subst q; exact hh.2.2
    have hd := hs p hp q hq h
    have hk := hmin q hq
    rcases le_total (A.x p) (A.x q) with hy | hy
    · rw [abs_of_nonpos (sub_nonpos.mpr hy)] at hd
      refine .inl ⟨?_, by linarith⟩
      by_contra! he'
      rw [abs_of_nonneg (sub_nonneg.mpr he')] at hk
      linarith [le_abs_self (u - A.x p)]
    rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hd
    refine .inr ⟨?_, by linarith⟩
    by_contra! he'
    rw [abs_of_nonpos (sub_nonpos.mpr he')] at hk
    linarith [neg_le_abs (u - A.x p)]
  by_cases h : p = q
  · subst q; exact hh.2.1.ge
  have ht := abs_sub_le (A.x p) v (A.x q)
  rw [abs_sub_comm (A.x p) v, hh.2.1] at ht
  linarith [hs p hp q hq h]

end ZilberPink.Energy.Cut.Axis
