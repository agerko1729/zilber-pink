import ZilberPink.MixedCuspCut
import Mathlib.Data.Int.Interval

/-! # Pure weight summands and the sum of their projections -/

namespace ZilberPink.MixedFiltrations

open Set

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (D : MixedFiltrations K E)

def pureWeight (j : ℤ) := D.part {i | i.1 = j}

noncomputable def projectWeight (j : ℤ) := D.cut {i | i.1 = j}

theorem pure_le (j : ℤ) : D.pureWeight j ≤ D.W j := by
  refine iSup₂_le fun i hi => ?_
  exact (inf_le_left.trans inf_le_left).trans (D.inc hi.le)

theorem projectWeight_mem (j : ℤ) (x : E) : D.projectWeight j x ∈ D.pureWeight j := D.cut_mem _ _

theorem pure_outside {j b : ℤ} (h : b < j) : D.pureWeight j ≤ D.part {i | i.1 ≤ b}ᶜ := by
  refine iSup₂_le fun i hi => D.cell_le_part ?_
  change ¬ i.1 ≤ b
  rw [show i.1 = j from hi]
  exact h.not_ge

theorem exists_sum_weights : ∃ s : Finset ℤ, ∀ x : E, ∑ j ∈ s, D.projectWeight j x = x := by
  classical
  obtain ⟨l,hl⟩ := D.low
  obtain ⟨u,hu⟩ := D.high
  let s := Finset.Ioc l u
  have he : ∑ i ∈ s, D.projectWeight i = LinearMap.id := by
    apply D.ext_piece
    intro j p x hx
    by_cases hz : x = 0
    · simp [hz]
    have hj : j ∈ s := by
      apply Finset.mem_Ioc.mpr
      refine ⟨lt_of_not_ge fun hj => ?_,le_of_not_gt fun hj => ?_⟩
      · have hh := D.inc hj hx.1.1
        rw [hl] at hh
        exact hz hh
      apply hz
      exact D.piece_prev hx (D.inc (show u ≤ j-1 by omega) (hu.symm ▸ Submodule.mem_top))
    rw [LinearMap.sum_apply,Finset.sum_eq_single j]
    · exact D.cut_piece hx rfl
    · exact fun i _ hi => D.cut_piece_zero hx hi.symm
    exact fun hn => (hn hj).elim
  refine ⟨s,fun x => ?_⟩
  rw [← LinearMap.sum_apply,he,LinearMap.id_apply]

end ZilberPink.MixedFiltrations
