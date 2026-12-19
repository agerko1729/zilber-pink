import ZilberPink.TransvectionPair
import ZilberPink.TransvectionElliptic

/-!
# Exact elliptic ranks for every nonzero slope different from one and minus one
-/

namespace ZilberPink.Legendre.Dilation

open Set Coordinates AffineLine
noncomputable section

variable {c : ℂ} (h : c ≠ 0) (hp : c ≠ 1) (hm : c ≠ -1)

include h hp hm in
theorem distinct_branches : Parameter.branches 1 0 ≠ Parameter.branches c ((1-c)/2) := by
  intro he
  have hz : (0 : ℂ) ∈ Parameter.branches c ((1-c)/2) := by rw [← he]; simp [Parameter.branches]
  rcases (Parameter.mem_branches h _ _).mp hz with hf | hf
  · apply hp
    linear_combination -2*hf
  apply hm
  linear_combination -2*hf

include hp hm in
theorem independent_loops (z : Space (poles c)) :
    (left c).variation.HasUnipotentLoop (right h).variation z ∧
      (right h).variation.HasUnipotentLoop (left c).variation z := by
  have hL (x : Space (poles c)) : (left c).f x = 1*coord x + 0 := by simp [left_f]
  have hR (x : Space (poles c)) : (right h).f x = c*coord x + (1-c)/2 := by
    change 1/2+c*(coord x-1/2) = _
    ring
  have he := distinct_branches h hp hm
  exact ⟨Parameter.loop_of_distinct_branches one_ne_zero hL h hR he z,
    Parameter.loop_of_distinct_branches h hR one_ne_zero hL he.symm z⟩

include hp hm in
theorem independent_ranks (z : Space (poles c)) :
    (system h).monodromyDimension z = 6 ∧ (system h).data.p (whole (Space (poles c))) = 1 ∧
      (system h).data.a (whole (Space (poles c))) = 2 := by
  obtain ⟨hu,hv⟩ := independent_loops h hp hm z
  exact (left c).variation.independent_unipotent_ranks (right h).variation rfl (smooth _) (sdim_whole _).le hu hv z

include hp hm in
theorem independent_moving {z : Space (poles c)} (D : (system h).MonodromySplit (smooth (poles c)) z) :
    D.s = 6 ∧ D.moving.variation.data.p (whole (Space (poles c))) = 1 ∧
      D.moving.variation.data.a (whole (Space (poles c))) = 2 ∧
      D.moving.variation.FullMonodromyLie (smooth (poles c)) z := by
  obtain ⟨hu,hv⟩ := independent_loops h hp hm z
  exact (left c).variation.independent_unipotent_moving (right h).variation rfl (smooth _) (sdim_whole _).le hu hv D

end
end ZilberPink.Legendre.Dilation
