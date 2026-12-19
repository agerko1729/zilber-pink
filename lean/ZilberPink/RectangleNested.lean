import ZilberPink.RectangleDistance

/-!
# The two external readings of the trace experiment
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

/-- One use of (H5), specified by actual points and their product distances.
    The last argument is the observed squared distance. -/
structure Reading (a H D R : ℝ) where
  X : Type
  [metric : PseudoMetricSpace X]
  mids : HasMidpoints X
  b : X
  e : X
  p : X
  u : X
  m : X
  q : X
  w : X
  square : Square b e p u m q a
  first : dist p w ^ 2 = (H-1)^2*a^2 + D
  second : dist q w ^ 2 = (H-2)^2*a^2 + D
  observed : dist u w ^ 2 = R

attribute [instance] Reading.metric

variable {a H J D R : ℝ}

theorem Reading.bounds (s : Reading a H D R) (h : 1 < H) :
    0 ≤ R-H^2*a^2-D ∧ R-H^2*a^2-D ≤ D/(H-1) := by
  have hs := s.square.read s.mids s.w H D h s.first s.second
  rwa [s.observed] at hs

structure Nested (a H J D R : ℝ) where
  between : ℝ
  inside : Reading a J D between
  outside : Reading a H between R

theorem Nested.lower (s : Nested a H J D R) (h : 1 < H) (j : 1 < J) :
    D ≤ R - (H^2+J^2)*a^2 := by
  linarith only [(s.inside.bounds j).1,(s.outside.bounds h).1]

theorem Nested.upper (s : Nested a H J 0 R) (h : 1 < H) (j : 1 < J) :
    R - (H^2+J^2)*a^2 ≤ J^2*a^2/(H-1) := by
  obtain ⟨hl,hu⟩ := s.inside.bounds j
  rw [zero_div] at hu
  have he : s.between = J^2*a^2 := by linarith only [hl,hu]
  have hr := (s.outside.bounds h).2
  rw [he] at hr
  linarith only [hr]

end
end ZilberPink.Trace.Rectangle
