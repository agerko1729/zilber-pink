import Mathlib.NumberTheory.Height.Northcott
import Mathlib.NumberTheory.Height.Projectivization

/-!
# Coordinate bounds and projective Northcott finiteness

With the height attached to a fixed admissible family of absolute
values, every affine coordinate is bounded in height by the
homogeneous tuple. The bounds are unchanged by the choice of
representative. Northcott finiteness for scalars then gives the
same property on projective space over that field. These statements
use Mathlib's heights, without dividing by a field degree.
-/

namespace ZilberPink.ProjectiveHeight

open Height

variable {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι]

/-- A ratio of coordinates has height bounded by that of the
tuple. In the case of a zero denominator the ratio is zero and
has multiplicative height one. -/
theorem mulHeight₁_div_le (x : ι → K) (i j : ι) :
    mulHeight₁ (x i / x j) ≤ mulHeight x := by
  have he : x ∘ ![i, j] = ![x i, x j] := by ext t; fin_cases t <;> rfl
  rw [mulHeight₁_div_eq_mulHeight, ← he]
  exact mulHeight_comp_le _ _

theorem logHeight₁_div_le (x : ι → K) (i j : ι) :
    logHeight₁ (x i / x j) ≤ logHeight x :=
  Real.log_le_log (mulHeight₁_pos _) (mulHeight₁_div_le x i j)

omit [AdmissibleAbsValues K] in
/-- Bounded ratios separate projective points, even when some
coordinates vanish. -/
private theorem northcott_of_ratios (h : K → ℝ) [Northcott h]
    (H : Projectivization K (ι → K) → ℝ)
    (hb : ∀ (x : Projectivization K (ι → K)) i j, h (x.rep i / x.rep j) ≤ H x) :
    Northcott H := by
  constructor
  intro B
  let S := {a : K | h a ≤ B}
  let T := {x : Projectivization K (ι → K) | H x ≤ B}
  have : Finite S := (Northcott.finite_le (h := h) B).to_subtype
  let ratios : T → ι → ι → S := fun x i j =>
    ⟨x.val.rep i / x.val.rep j, (hb x.val i j).trans x.property⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective ratios
  intro x y he
  apply Subtype.ext
  have he' (i j : ι) : x.val.rep i / x.val.rep j = y.val.rep i / y.val.rep j :=
    congrArg Subtype.val (congrFun (congrFun he i) j)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp x.val.rep_nonzero
  rw [← x.val.mk_rep, ← y.val.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨x.val.rep j / y.val.rep j, funext fun i => ?_⟩
  change x.val.rep j / y.val.rep j * y.val.rep i = x.val.rep i
  calc
    _ = y.val.rep i / y.val.rep j * x.val.rep j := by simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [← he' i j, div_mul_cancel₀ _ hj]

/-- Over a field with Northcott finiteness for multiplicative
height, projective points of bounded multiplicative height are finite. -/
instance northcott_mulHeight [Northcott (mulHeight₁ (K := K))] :
    Northcott (Projectivization.mulHeight (K := K) (ι := ι)) := by
  apply northcott_of_ratios mulHeight₁
  intro x i j
  calc
    _ ≤ mulHeight x.rep := mulHeight₁_div_le x.rep i j
    _ = x.mulHeight := by rw [← Projectivization.mulHeight_mk x.rep_nonzero, x.mk_rep]

/-- Scalar Northcott finiteness for logarithmic height suffices.
Mathlib derives it from the multiplicative property. -/
instance northcott_logHeight [Northcott (logHeight₁ (K := K))] :
    Northcott (Projectivization.logHeight (K := K) (ι := ι)) := by
  apply northcott_of_ratios logHeight₁
  intro x i j
  calc
    _ ≤ logHeight x.rep := logHeight₁_div_le x.rep i j
    _ = x.logHeight := by rw [← Projectivization.logHeight_mk x.rep_nonzero, x.mk_rep]

end ZilberPink.ProjectiveHeight
