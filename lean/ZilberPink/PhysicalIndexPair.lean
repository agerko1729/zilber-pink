import ZilberPink.PhysicalIndexDifferential

/-!
# The trace pairing for the residue comparison

Lagrange interpolation cancels the values of the
section-form pairing, including its term at infinity.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal Module
open scoped ComplexOrder
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {d : Fin r → ℤ}

def weight (t : Points P) : ℂ := t.elim (-1) (fun z => (poles (P.erase z.val) z.val)⁻¹)

theorem weight_ne (t : Points P) : weight t ≠ 0 := by
  cases t with
  | none => exact neg_ne_zero.mpr one_ne_zero
  | some z => exact inv_ne_zero ((poles_ne_zero _ _).mpr (Finset.notMem_erase _ _))

def pair : Edge P r →ₗ[ℂ] Dual ℂ (Edge P r) where
  toFun Y :=
    { toFun := fun X => ∑ t, (Y t * X t).trace * weight t
      map_add' := fun _ _ => by simp only [Pi.add_apply,mul_add,trace_add,add_mul,Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply,mul_smul_comm,trace_smul,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply] }
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    change (∑ t, ((X t + Y t) * Z t).trace * weight t) = _
    simp only [add_mul,trace_add,Finset.sum_add_distrib]
    rfl
  map_smul' c X := by
    apply LinearMap.ext
    intro Z
    change (∑ t, ((c • X t) * Z t).trace * weight t) = _
    simp only [smul_mul_assoc,trace_smul,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    rfl

theorem pair_separates (Y : Edge P r) (h : ∀ X, pair Y X = 0) : Y = 0 := by
  classical
  funext t
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  let X : Edge P r := Pi.single t (Y t).conjTranspose
  have ht := h X
  change (∑ s, (Y s * X s).trace * weight s) = 0 at ht
  rw [Finset.sum_eq_single t,show X t = (Y t).conjTranspose by simp [X]] at ht
  · exact (mul_eq_zero.mp ht).resolve_right (weight_ne t)
  · intro s _ hs
    simp [X,hs]
  simp

theorem pair_commutator (A B X Y : Edge P r) :
    pair Y (commutator A B X) = -pair (commutator B A Y) X := by
  change (∑ t, (Y t * (X t*A t - B t*X t)).trace * weight t) =
    -(∑ t, ((Y t*B t - A t*Y t)*X t).trace * weight t)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_sub,sub_mul,trace_sub,trace_sub,← mul_assoc,← mul_assoc,
    trace_mul_comm (Y t * X t) (A t),mul_assoc (A t) (Y t) (X t)]
  ring

theorem pair_boundary (Y : space d 0) (X : space d (P.card-1)) :
    pair (edgeMap P d 0 Y) (edgeMap P d (P.card-1) X) = 0 := by
  have hy := mem_space.mp Y.property
  have hx := mem_space.mp X.property
  have hh := hy.mul hx
  have hg := top_mul hy hx
  rw [zero_add] at hh hg
  have ht := trace_interpolation hh
  rw [hg,← Finset.sum_coe_sort] at ht
  simp only [evaluate_mul,div_eq_mul_inv] at ht
  change (∑ t : Points P, (edgeMap P d 0 Y t * edgeMap P d (P.card-1) X t).trace * weight t) = 0
  rw [Fintype.sum_option]
  change (top d 0 Y.val * top d (P.card-1) X.val).trace * (-1) +
    (∑ z : ↥P, (evaluate Y.val z.val * evaluate X.val z.val).trace * (poles (P.erase z.val) z.val)⁻¹) = 0
  rw [← ht,mul_neg_one,neg_add_cancel]

end
end ZilberPink.Fuchsian.Physical
