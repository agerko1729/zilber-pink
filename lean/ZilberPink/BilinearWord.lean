import ZilberPink.DetectorPairing
import ZilberPink.DetectorTransport

/-!
# Families of bilinear tensors

The column label of the padded square distinguishes the members of
a family. Each transforms independently by matrix congruence.
-/

noncomputable section

namespace ZilberPink.Coordinates.Tensor

variable {r : ℕ}

private def squareIndex (c : Slot r 2) (i j : Fin r) : Word r 2 1 :=
  fun _ => (![some i, some j], c)

/-- Simultaneous encoding of bilinear tensors, without padded row entries. -/
def bilinearWord (A : Slot r 2 → Mat r) : Word r 2 1 → ℂ :=
  ∑ c, ∑ i, ∑ j, Pi.single (squareIndex c i j) (A c i j)

private theorem rho_squareIndex (T : Mat r) (s : Word r 2 1) (c : Slot r 2) (i j : Fin r) :
    rho 2 1 T s (squareIndex c i j) =
      if (s 0).2 = c then pad T ((s 0).1 0) (some i) * pad T ((s 0).1 1) (some j) else 0 := by
  simp [rho, Plucker.power, Stack.block, act, squareIndex, Fin.prod_univ_two]

private theorem bilinearWord_action (T : Mat r) (A : Slot r 2 → Mat r) (s : Word r 2 1) :
    (rho 2 1 T).mulVec (bilinearWord A) s =
      match (s 0).1 0, (s 0).1 1 with
      | some i, some j => (T * A (s 0).2 * T.transpose) i j
      | _, _ => 0 := by
  let L := (LinearMap.proj s).comp (rho 2 1 T).mulVecLin
  change L (bilinearWord A) = _
  have he (c : Slot r 2) (i j : Fin r) :
      L (Pi.single (squareIndex c i j) (A c i j)) = rho 2 1 T s (squareIndex c i j) * A c i j :=
    dotProduct_single _ _ _
  simp only [bilinearWord, map_sum, he, rho_squareIndex]
  rw [Finset.sum_eq_single (s 0).2]
  · simp only [ite_true]
    cases (s 0).1 0 with
    | none => simp [pad]
    | some i =>
      cases (s 0).1 1 with
      | none => simp [pad]
      | some j =>
        simp only [pad, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  · intro b _ hb
    simp [hb.symm]
  · simp

private theorem bilinearWord_entry (A : Slot r 2 → Mat r) (s : Word r 2 1) :
    bilinearWord A s =
      match (s 0).1 0, (s 0).1 1 with
      | some i, some j => A (s 0).2 i j
      | _, _ => 0 := by
  simpa only [rho_one, Matrix.one_mulVec, Matrix.transpose_one, one_mul, mul_one] using
    bilinearWord_action 1 A s

private theorem bilinearWord_at (A : Slot r 2 → Mat r) (c : Slot r 2) (i j : Fin r) :
    bilinearWord A (squareIndex c i j) = A c i j := by
  rw [bilinearWord_entry]
  rfl

theorem bilinearWord_injective : Function.Injective (bilinearWord (r := r)) := by
  intro A B h
  ext c i j
  simpa only [bilinearWord_at] using congrFun h (squareIndex c i j)

theorem bilinearWord_mulVec (T : Mat r) (A : Slot r 2 → Mat r) :
    (rho 2 1 T).mulVec (bilinearWord A) = bilinearWord (fun c => T * A c * T.transpose) := by
  funext s
  rw [bilinearWord_action, bilinearWord_entry]

theorem bilinearWord_smul (a : ℂ) (A : Slot r 2 → Mat r) :
    bilinearWord (fun c => a • A c) = a • bilinearWord A := by
  funext s
  rw [Pi.smul_apply, bilinearWord_entry, bilinearWord_entry]
  cases (s 0).1 0 <;> cases (s 0).1 1 <;> simp

theorem integral_bilinearWord {A : Slot r 2 → Mat r} (h : ∀ c, FixedSpan.Integral (A c)) :
    IntegralVec (bilinearWord A) := by
  intro s
  rw [bilinearWord_entry]
  cases (s 0).1 0 <;> cases (s 0).1 1
  all_goals first | exact ⟨0, Int.cast_zero⟩ | exact h _ _ _

theorem degree_of_bilinearWord {A : Slot r 2 → Mat r} {s : Word r 2 1}
    (h : bilinearWord A s ≠ 0) : degree s = 2 := by
  rw [bilinearWord_entry] at h
  simp only [degree, Fin.sum_univ_one, Fin.sum_univ_two]
  cases hx : (s 0).1 0 <;> cases hy : (s 0).1 1 <;> simp [hx, hy] at h ⊢

private theorem pair_bilinearWord (Q : Matrix (Fin r) (Fin r) ℚ) (A B : Slot r 2 → Mat r) :
    pair 2 1 Q (bilinearWord A) (bilinearWord B) =
      ∑ c, ∑ j, pairing Q ((A c).col j) ((B c * (Q.map (algebraMap ℚ ℂ)).transpose).col j) := by
  rw [pair, bilinearWord_mulVec]
  unfold bilinearWord at ⊢
  simp only [sum_dotProduct, single_dotProduct]
  change (∑ c, ∑ i, ∑ j, A c i j * bilinearWord _ (squareIndex c i j)) = _
  simp only [bilinearWord_at, mul_assoc, pairing_eq_dotProduct]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  rfl

theorem pair_bilinearWord_of_isometry {Q : Matrix (Fin r) (Fin r) ℚ} (P : Mat r)
    (E : Slot r 2 → Mat r) (he : ∀ c v u, pairing Q ((E c).mulVec v) ((E c).mulVec u) = pairing Q v u) :
    let v := bilinearWord (fun c => E c * P)
    let u := bilinearWord (fun _ => P)
    pair 2 1 Q v v = pair 2 1 Q u u := by
  dsimp only
  rw [pair_bilinearWord, pair_bilinearWord]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]
  exact he c _ _

end ZilberPink.Coordinates.Tensor
