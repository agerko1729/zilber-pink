import ZilberPink.YXStrip
import Mathlib.Data.Finset.Sort

/-!
# Intervals between successive projected punctures
-/

namespace ZilberPink.Scott

open Set

variable {k : ℕ} (q : Fin k → ℝ)

def Strip (i : Fin (k+1)) (u : ℝ) : Prop :=
  ∀ j, (j.val < i.val → q j < u) ∧ (i.val ≤ j.val → u < q j)

theorem Strip.ne {i u} (h : Strip q i u) (j : Fin k) : u ≠ q j := by
  rcases lt_or_ge j.val i.val with ht | ht
  · exact ((h j).1 ht).ne'
  exact ((h j).2 ht).ne

theorem strip_first {u} (h : ∀ j, u < q j) : Strip q 0 u :=
  fun j => ⟨fun e => (Nat.not_lt_zero _ e).elim,fun _ => h j⟩

theorem strip_last {u} (h : ∀ j, q j < u) : Strip q (Fin.last k) u :=
  fun j => ⟨fun _ => h j,fun e => (j.isLt.not_ge e).elim⟩

theorem in_strip (hq : StrictMono q) {u : ℝ} (hu : ∀ i, u ≠ q i) : ∃ i, Strip q i u := by
  classical
  let S := Finset.univ.filter fun j => u < q j
  by_cases he : S.Nonempty
  · let i := S.min' he
    have hi := (Finset.mem_filter.mp (Finset.min'_mem S he)).2
    refine ⟨i.castSucc,fun j => ⟨fun hj => ?_,fun hj => hi.trans_le (hq.monotone hj)⟩⟩
    rcases lt_or_gt_of_ne (hu j) with h | h
    · have ht : i ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      exact (not_lt.mpr ht hj).elim
    exact h
  refine ⟨_,strip_last q fun j => ?_⟩
  rcases lt_or_gt_of_ne (hu j) with h | h
  · exact (he ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩).elim
  exact h

theorem strip_adjacent {h d : ℝ} (hm : StrictMono q) (hg : ∀ i j, i ≠ j → h ≤ |q i - q j|)
    (hd : 0 < d) (he : d < h) (i : Fin k) :
    Strip q i.castSucc (q i - d) ∧ Strip q i.succ (q i + d) := by
  have hb (i j : Fin k) (e : i < j) : q i + d < q j := by
    have ht := hg j i e.ne'
    rw [abs_of_pos (sub_pos.mpr (hm e))] at ht
    linarith
  constructor
  · intro j
    exact ⟨fun hj => lt_sub_iff_add_lt.mpr (hb j i hj),
      fun hj => (sub_lt_self _ hd).trans_le (hm.monotone hj)⟩
  intro j
  exact ⟨fun hj => (hm.monotone (Nat.lt_succ_iff.mp hj)).trans_lt (lt_add_of_pos_right _ hd),
    fun hj => hb i j hj⟩

theorem strip_sample {h : ℝ} (hm : StrictMono q) (hg : ∀ i j, i ≠ j → h ≤ |q i - q j|)
    (hh : 0 < h) (i : Fin (k+1)) : ∃ u, Strip q i u := by
  refine Fin.cases ?_ (fun j => ⟨_,(strip_adjacent q hm hg (half_pos hh) (half_lt_self hh) j).2⟩) i
  obtain ⟨u,hu⟩ := (finite_range q).bddBelow
  exact ⟨u-1,strip_first q fun j => (sub_one_lt _).trans_le (hu (mem_range_self j))⟩

end ZilberPink.Scott
