import ZilberPink.CMExplicitReciprocal
import ZilberPink.LegendreReciprocalLocus

/-!
# The two numerical points of the reciprocal Legendre curve
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Coordinates AffineLine
noncomputable section

theorem simultaneous_iff_root (x : Line) : x ∈ simultaneous ↔ (coord x)^2-coord x+1 = 0 := by
  rw [mem_simultaneous]
  constructor
  · rintro ⟨h,h'⟩
    exact ((reciprocal_exact _ _).mp ⟨h,h',j_product (coord_notMem x)⟩).1
  intro h
  rw [fixed_of_root h]
  exact ⟨exceptional_of_root h,exceptional_of_root h⟩

private theorem root₁ : (CM.principal 3)^2-CM.principal 3+1 = 0 := by
  have he : (↑(Real.sqrt 3):ℂ)^2 = 3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [show CM.principal 3 = (1+Complex.I*Real.sqrt 3)/2 by norm_num [CM.principal]]
  linear_combination (↑(Real.sqrt 3):ℂ)^2/4 * Complex.I_sq - he/4

private theorem root₂ : (1-CM.principal 3)^2-(1-CM.principal 3)+1 = 0 := by
  linear_combination root₁

/-- The parameter (1+i√3)/2. -/
def plus : Line := of (CM.principal 3) (avoids_of_root root₁)

/-- The parameter (1−i√3)/2. -/
def minus : Line := of (1-CM.principal 3) (avoids_of_root root₂)

theorem plus_ne_minus : plus ≠ minus := by
  intro he
  have hh : CM.principal 3 = 1-CM.principal 3 := congrArg coord he
  exact (avoids (avoids_of_root root₁)).2.2.2.1 (by linear_combination hh/2)

theorem simultaneous_eq_pair : simultaneous = {plus,minus} := by
  ext x
  have he : (coord x)^2-coord x+1 = (coord x - coord plus)*(coord x - coord minus) := by
    simp only [plus,minus,coord_of]
    linear_combination root₁
  rw [simultaneous_iff_root,he,mul_eq_zero,sub_eq_zero,sub_eq_zero,coord_injective.eq_iff,
    coord_injective.eq_iff,mem_insert_iff,mem_singleton_iff]

theorem numerical_locus_eq_pair : locus system.data.numerical = {plus,minus} :=
  numerical_locus.trans simultaneous_eq_pair

theorem numerical_eq_pair : system.data.numerical = {point plus,point minus} := by
  ext Y
  rw [numerical_iff,simultaneous_eq_pair]
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨x,rfl | rfl,he⟩
    · exact Or.inl (SetLike.coe_injective he)
    exact Or.inr (SetLike.coe_injective he)
  rintro (rfl | rfl)
  · exact ⟨plus,Or.inl rfl,rfl⟩
  exact ⟨minus,Or.inr rfl,rfl⟩

theorem curve_inter_simultaneous :
    (curve : Set PeriodSquare.Plane) ∩ PeriodSquare.simultaneous = {toSquare plus,toSquare minus} := by
  rw [← image_simultaneous,simultaneous_eq_pair,image_pair]

end
end ZilberPink.Legendre.Reciprocal
