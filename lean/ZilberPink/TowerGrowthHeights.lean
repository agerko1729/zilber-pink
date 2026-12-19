import ZilberPink.FaceGrowthBox

/-!
# Ordered heights and products of successive ratios

A list records the smaller faces in increasing order of inclusion.
The full set of indices is implicit at the end of the list.
-/

namespace ZilberPink.Coordinates.JointCusp.Tower

variable {k : ℕ}

abbrev Index (k : ℕ) := Finset (Fin k)

def first : List (Index k) → Index k
  | [] => Finset.univ
  | I::_ => I

def admissible (y : Index k → ℝ) (b : ℝ) : List (Index k) → Prop
  | [] => b ≤ y Finset.univ
  | I::T => y (first T) ≤ y I ∧ admissible y b T

def height (y : Index k → ℝ) : List (Index k) → Fin k → ℝ
  | [], _ => y Finset.univ
  | I::T, i => if i ∈ I then y I else height y T i

noncomputable def factor (y : Index k → ℝ) (a : Index k → ℤ) : List (Index k) → ℝ
  | [] => y Finset.univ ^ a Finset.univ
  | I::T => (y I / y (first T)) ^ a I * factor y a T

variable {y : Index k → ℝ} {b c : ℝ} {T : List (Index k)}

theorem admissible_mono (h : admissible y b T) (hc : c ≤ b) : admissible y c T := by
  induction T with
  | nil => exact hc.trans h
  | cons I T ih => exact ⟨h.1,ih h.2⟩

theorem first_ge (h : admissible y b T) : b ≤ y (first T) := by
  induction T with
  | nil => exact h
  | cons I T ih => exact (ih h.2).trans h.1

theorem height_ge (h : admissible y b T) (i : Fin k) : b ≤ height y T i := by
  induction T with
  | nil => exact h
  | cons I T ih =>
    rw [height]
    split
    · exact first_ge h
    exact ih h.2

theorem height_first (i : Fin k) (hi : i ∈ first T) : height y T i = y (first T) := by
  cases T with
  | nil => rfl
  | cons I T => exact if_pos hi

theorem factor_pos (a : Index k → ℤ) (h : admissible y b T) (hb : 0 < b) : 0 < factor y a T := by
  induction T with
  | nil => exact zpow_pos (hb.trans_le h) _
  | cons I T ih =>
    exact mul_pos (zpow_pos (div_pos (hb.trans_le (first_ge h)) (hb.trans_le (first_ge h.2))) _) (ih h.2)

theorem factor_add (a : Index k → ℤ) (d : ℤ) (h : admissible y b T) (hb : 0 < b) :
    factor y (fun I => a I+d) T = factor y a T * y (first T)^d := by
  induction T with
  | nil => exact zpow_add₀ (hb.trans_le h).ne' _ _
  | cons I T ih =>
    have hs := hb.trans_le (first_ge h.2)
    have ht := hs.trans_le h.1
    have he : (y I/y (first T))^d * y (first T)^d = y I^d := by rw [← mul_zpow,div_mul_cancel₀ _ hs.ne']
    rw [factor,factor,ih h.2,zpow_add₀ (div_pos ht hs).ne']
    change _ = _ * y I^d
    rw [← he]
    ring

end ZilberPink.Coordinates.JointCusp.Tower
