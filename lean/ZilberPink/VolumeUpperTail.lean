import ZilberPink.VolumeSlopes

/-!
# The strict upper-tail function prescribed by shifted volumes
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b : X)

def tail (s : ℝ) := ⨆ n : ℕ, V.slopeTail a b n s

theorem le_tail (s : ℝ) (n : ℕ) : V.slopeTail a b n s ≤ V.tail a b s := by
  apply le_ciSup (f := fun j => V.slopeTail a b j s) _ n
  exact ⟨1,by rintro _ ⟨j,rfl⟩; exact (V.slopeTail_range a b j s).2⟩

theorem tail_range (s : ℝ) : V.tail a b s ∈ Icc 0 1 :=
  ⟨(V.slopeTail_range a b 0 s).1.trans (V.le_tail a b s 0),ciSup_le fun n => (V.slopeTail_range a b n s).2⟩

theorem tail_next (s : ℝ) (n : ℕ) : V.tail a b (s+step n) ≤ V.slopeTail a b n s := by
  apply ciSup_le
  intro m
  simpa using V.slopeTail_before a b (s+step n) m n

theorem tail_anti : Antitone (V.tail a b) := fun _ _ h =>
  ciSup_le fun n => (V.slopeTail_anti a b n h).trans (V.le_tail a b _ n)

theorem tail_continuousRight (s : ℝ) : ContinuousWithinAt (V.tail a b) (Ici s) s := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have he : ∃ n, r < V.slopeTail a b n s := by
      by_contra! hn
      exact (not_le_of_gt hr) (ciSup_le hn)
    obtain ⟨n,hn⟩ := he
    have hu := ((V.slopeTail_continuous a b n).tendsto s).eventually (lt_mem_nhds hn)
    exact (hu.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.trans_le (V.le_tail a b t n)
  intro r hr
  exact eventually_mem_nhdsWithin.mono fun t ht => (V.tail_anti a b ht).trans_lt hr

end Volume

end
end ZilberPink.Transport
