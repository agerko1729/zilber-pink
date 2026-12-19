import ZilberPink.DiskLiftEmbeddings
import ZilberPink.DiskLiftClosedField

/-!
# A norm-compatible list of extensions of each finite place
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

variable {k L H : Type} [Field k] [Field L] [Algebra k L]

private def pull [Field H] (a : AbsoluteValue H ℝ) (h : L →+* H) : AbsoluteValue L ℝ where
  toFun x := a (h x)
  nonneg' _ := a.nonneg _
  eq_zero' x := by rw [a.eq_zero, map_eq_zero]
  map_mul' x y := by rw [map_mul,map_mul]
  add_le' x y := by rw [map_add]; exact a.add_le _ _

structure Lift (L : Type) [Field L] [Algebra k L] (a : AbsoluteValue k ℝ) where
  value : Fin (Module.finrank k L) → AbsoluteValue L ℝ
  nonarch : ∀ i, IsNonarchimedean (value i)
  restricts : ∀ i x, value i (algebraMap k L x) = a x
  norm : ∀ y : L, ∏ i, value i y = a (Algebra.norm k y)

theorem Lift.log_sum {a : AbsoluteValue k ℝ} (S : Lift L a) {y : L} (hy : y ≠ 0) :
    ∑ i, Real.log (S.value i y) = Real.log (a (Algebra.norm k y)) := by
  rw [← S.norm,Real.log_prod]
  exact fun i _ => (S.value i).ne_zero_iff.mpr hy

variable [FiniteDimensional k L] [Algebra.IsSeparable k L]

theorem exists_lift (a : AbsoluteValue k ℝ) (ha : IsNonarchimedean a) : Nonempty (Lift L a) := by
  obtain ⟨H,hH,halg,φ,v,hv,he⟩ := exists_closedField a ha
  letI := hH
  letI := halg
  obtain ⟨S⟩ := exists_above (L:=L) φ
  refine ⟨⟨fun i => pull v (S.map i),?_,?_,?_⟩⟩
  · intro i x y
    change v (S.map i (x+y)) ≤ max (v (S.map i x)) (v (S.map i y))
    rw [map_add]
    exact hv _ _
  · intro i x
    change v (S.map i (algebraMap k L x)) = a x
    rw [S.extends_map,he]
  intro y
  change (∏ i, v (S.map i y)) = _
  rw [← map_prod,S.norm,he]

end FieldCover
end
end ZilberPink.Precision.DiskMoments
