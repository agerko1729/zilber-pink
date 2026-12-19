import ZilberPink.StepFrameScaled

/-!
# Uniform normalization of the basis change on a chain of faces
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open Module Tower
variable {k : ℕ} {N : Fin k → Mat r} {D : FaceSystem N}
  {b c : Basis (Fin r) ℂ (Vec r)} {T : List (Index k)} {m : Fin r → Index k → ℤ}
  (hb : D.Adapted (T ++ [Finset.univ]) b m) (hc : D.Adapted (T ++ [Finset.univ]) c m)
  {y : Index k → ℝ} (hy : admissible y 1 T)

include hb hc hy in
theorem change_bound (i j : Fin r) :
    ‖transfer b c (weights m y T) 1 i j‖ ≤ ‖c.coord i (b j)‖ := by
  have ha : ∀ I ∈ T ++ [Finset.univ], ∀ j,
      MapsTo (1:Mat r).mulVec ((D.chains I).level j) ((D.chains I).level (j-0)) := by
    intro I _ j v hv
    simpa only [sub_zero,one_mulVec] using hv
  have he : factor y (fun _ => 0) T = (1:ℝ)^2 := by
    clear hb hc ha hy
    induction T with
    | nil => simp [factor]
    | cons I T ih => simp [factor,ih]
  simpa only [mul_one,one_mulVec] using scaled hb hc hy 1 _ zero_le_one he ha i j

def wide (z : Vec k) (y : Index k → ℝ) (T : List (Index k)) (R : ℝ) :=
  ∀ i, |(z i).re| ≤ R ∧ |(z i).im| ≤ height y T i

theorem wide.norm {z : Vec k} {R : ℝ} (h : wide z y T R)
    (hy : admissible y 1 T) (i : Fin k) :
    ‖z i‖ ≤ (|R| + 1) * height y T i := by
  have he := mul_le_mul_of_nonneg_left (height_ge hy i) (abs_nonneg R)
  calc
    _ ≤ |(z i).re| + |(z i).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ |R| * height y T i + height y T i := add_le_add
      ((h i).1.trans ((le_abs_self R).trans (by simpa using he))) (h i).2
    _ = _ := by ring
end
end ZilberPink.Coordinates.JointCusp.StepFrame
