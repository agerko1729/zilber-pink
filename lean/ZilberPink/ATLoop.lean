import ZilberPink.ATFrame
import ZilberPink.ATMonodromy

/-!
# Checking the extension on the original moving loops

Compatibility over the complex numbers is an equality of
integral matrices. It thus holds over any coefficient field.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set EndHodge Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
    {K Γ : Type*} [Field K] [Group Γ] {N : Subgroup Γ} [N.Normal] {σ : N →* Square K r}

private theorem integral_eq {k l : ℕ} {A B : Matrix (Fin k) (Fin l) ℤ}
    (h : A.map (Int.castRingHom ℂ) = B.map (Int.castRingHom ℂ)) : A = B :=
  Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)

theorem integral_loop_action (γ : Path (M.point z) (M.point z)) {A C : Square ℤ r} {B : Square ℤ D.s}
    (ha : A.map (Int.castRingHom ℂ) = (V.transportChange γ).l)
    (hc : C.map (Int.castRingHom ℂ) = (V.transportChange γ).v)
    (hb : B.map (Int.castRingHom ℂ) = (D.moving.variation.transportChange γ).l) :
    D.E.entry * B = pair A C * D.E.entry := by
  apply integral_eq
  rw [Matrix.map_mul, Matrix.map_mul, pair_map, ha, hc, hb]
  have h := D.moving.intertwine_transport γ
  rw [end_transport, based_loop, EndHodge.action, Matrix.inv_eq_right_inv (V.transportChange γ).lv] at h
  exact h

theorem moving_loop_action (A : MovingData σ D.E) (γ : Path (M.point z) (M.point z))
    (a : N) {T : Square ℤ r} {U : Square ℤ D.s}
    (ht : T.map (Int.castRingHom ℂ) = (V.transportChange γ).l)
    (hu : U.map (Int.castRingHom ℂ) = (D.moving.variation.transportChange γ).l)
    (ha : σ a = T.map (Int.castRingHom K)) :
    A.action (a : Γ) = (U.map (Int.castRingHom K)).mulVecLin := by
  choose C hC using (V.transportChange_integral γ).2
  have hc : (Matrix.of C).map (Int.castRingHom ℂ) = (V.transportChange γ).v := Matrix.ext hC
  have hm : T * Matrix.of C = 1 := by
    apply integral_eq
    rw [Matrix.map_mul, ht, hc, (V.transportChange γ).lv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hi : σ a⁻¹ = (Matrix.of C).map (Int.castRingHom K) := by
    have he : σ a * (Matrix.of C).map (Int.castRingHom K) = 1 := by
      rw [ha, ← Matrix.map_mul, hm, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_one (σ a⁻¹), ← he, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have h := D.integral_loop_action γ ht hc hu
  apply LinearMap.ext
  intro x
  apply (D.E.left_asMatrix K).injective
  rw [A.inner, ha, hi]
  change _ = unpack ((D.E.entry.map (Int.castRingHom K)).mulVec ((U.map (Int.castRingHom K)).mulVec x))
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_mul, pair_map, ← Matrix.mulVec_mulVec, unpack_mulVec]
  rfl

end ZilberPink.Coordinates.Variation.MonodromySplit
