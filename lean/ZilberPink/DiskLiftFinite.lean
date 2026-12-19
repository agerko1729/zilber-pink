import ZilberPink.DiskLiftPlaces
import ZilberPink.DiskMeasureValuation

/-!
# Finite support of the nonarchimedean contributions

Outside the supports of the minpoly coefficients, the element is integral at
every lifted absolute value. Apply the same argument to its inverse.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

variable {k L H : Type} [Field k] [Field L] [Algebra k L]

open Polynomial Filter FunctionField

private theorem sum_lt (a : AbsoluteValue L ℝ) (ha : IsNonarchimedean a) {B : ℝ} (hb : 0 < B)
    (w : ℕ → L) (s : Finset ℕ) (h : ∀ i ∈ s, a (w i) < B) : a (∑ i ∈ s, w i) < B := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha _ _).trans_lt (max_lt (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem Lift.le_one {a : AbsoluteValue k ℝ} (S : Lift L a) {x : L} (hx : IsIntegral k x)
    (hc : ∀ i < (minpoly k x).natDegree, a ((minpoly k x).coeff i) ≤ 1) (j : Fin (Module.finrank k L)) :
    S.value j x ≤ 1 := by
  let p := minpoly k x
  let m := p.natDegree
  let b := S.value j
  let w := fun i => algebraMap k L (p.coeff i)*x^i
  have he : ∑ i ∈ Finset.range m, w i = -x^m := by
    have h := minpoly.aeval k x
    rw [aeval_def,eval₂_eq_sum_range,Finset.sum_range_succ,coeff_natDegree,(minpoly.monic hx).leadingCoeff,
      map_one,one_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  by_contra! h
  have h₀ : 0 < b x := zero_lt_one.trans h
  have h' (i : ℕ) (hi : i ∈ Finset.range m) : b (w i) < (b x)^m := by
    unfold w
    rw [map_mul,map_pow,show b (algebraMap k L (p.coeff i)) = a (p.coeff i) from S.restricts _ _]
    exact (mul_le_of_le_one_left (pow_nonneg h₀.le _) (hc i (Finset.mem_range.mp hi))).trans_lt
      (pow_lt_pow_right₀ h (Finset.mem_range.mp hi))
  have hv := sum_lt b (S.nonarch j) (pow_pos h₀ m) w _ h'
  rw [he,AbsoluteValue.map_neg,map_pow] at hv
  exact lt_irrefl _ hv

variable {n : ℕ} [Algebra (K n) L] [FiniteDimensional (K n) L]
    (S : ∀ v : Option (ZPoly n), Lift L (atPlace v))

theorem eventually_integral (x : L) : ∀ᶠ v : ZPoly n in cofinite, ∀ i, (S (some v)).value i x ≤ 1 := by
  let p := minpoly (K n) x
  have ht (j : Fin p.natDegree) : ∀ᶠ v : ZPoly n in cofinite, atPlace (some v) (p.coeff j) ≤ 1 := by
    rcases eq_or_ne (p.coeff j) 0 with h|h
    · simp [h]
    filter_upwards [(orders (p.coeff j)).2.support.finite_toSet.compl_mem_cofinite] with v hv
    exact (finitely_supported h hv).le
  filter_upwards [eventually_all.mpr ht] with v hv i
  exact (S (some v)).le_one (IsIntegral.of_finite _ _) (fun j hj => hv ⟨j,hj⟩) i

theorem eventually_unit {x : L} (hx : x ≠ 0) : ∀ᶠ v : ZPoly n in cofinite, ∀ i, (S (some v)).value i x = 1 := by
  filter_upwards [eventually_integral S x,eventually_integral S x⁻¹] with v h h' i
  let b := (S (some v)).value i
  have hi : b x * b x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hx,map_one]
  exact le_antisymm (h i) (hi.symm.le.trans (mul_le_of_le_one_right (b.nonneg _) (h' i)))

end FieldCover
end
end ZilberPink.Precision.DiskMoments
