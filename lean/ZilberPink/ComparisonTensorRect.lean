import ZilberPink.DetectorAction
import ZilberPink.HCAdjoint

/-!
# Rectangular action on padded tensor words

Row and column maps can be chosen independently. The square
action on Hodge tensors is the case of the identity column map.
-/

namespace ZilberPink.Coordinates.Tensor.Rectangular

open Matrix
noncomputable section

variable {I J K : Type} {r s t : ℕ}

private def pad (A : Matrix (Fin r) (Fin s) ℂ) : Matrix (Option (Fin r)) (Option (Fin s)) ℂ
  | none,none => 1
  | some i,some j => A i j
  | _,_ => 0

private theorem pad_mul (A : Matrix (Fin r) (Fin s) ℂ) (B : Matrix (Fin s) (Fin t) ℂ) :
    pad (A*B) = pad A * pad B := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_option]
  cases i <;> cases j <;> simp [pad,Matrix.mul_apply]

private theorem pad_sq (A : Mat r) : pad A = Tensor.pad A := by
  ext i j
  cases i <;> cases j <;> rfl

private def power (k : ℕ) (L : Matrix I J ℂ) : Matrix (Fin k → I) (Fin k → J) ℂ :=
  fun s t => ∏ j, L (s j) (t j)

private theorem power_mul [Fintype J] (k : ℕ) (L : Matrix I J ℂ) (M : Matrix J K ℂ) :
    power k (L * M) = power k L * power k M := by
  ext s t
  simp only [power,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private def pairMap (A B : Matrix I J ℂ) : Matrix (I × I) (J × J) ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

private theorem pairMap_mul [Fintype J] (A B : Matrix I J ℂ) (C D : Matrix J K ℂ) :
    pairMap (A*C) (B*D) = pairMap A B * pairMap C D := by
  ext i j
  simp only [pairMap,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_mul_mul_comm ..))

private theorem pairMap_one [DecidableEq I] (A : Matrix I I ℂ) : pairMap A 1 = Stack.block A := by
  ext i j
  simp [pairMap,Stack.block,Matrix.one_apply]

def action (m k : ℕ) (A B : Matrix (Fin r) (Fin s) ℂ) : Matrix (Word r m k) (Word s m k) ℂ :=
  power k (pairMap (power m (pad A)) (power m (pad B)))

theorem action_mul (m k : ℕ) (A B : Matrix (Fin r) (Fin s) ℂ) (C D : Matrix (Fin s) (Fin t) ℂ) :
    action m k (A*C) (B*D) = action m k A B * action m k C D := by
  simp only [action,pad_mul,power_mul,pairMap_mul]

theorem action_eq_rho (m k : ℕ) (A : Mat r) : action m k A 1 = rho m k A := by
  rw [action,pad_sq,pad_sq]
  change power k (pairMap (act m A) (act m 1)) = _
  rw [act_one,pairMap_one]
  rfl

theorem intertwines (m k : ℕ) {A : Matrix (Fin r) (Fin s) ℂ} {S : Mat s} {T : Mat r} (h : A*S = T*A) :
    action m k A A * rho m k S = rho m k T * action m k A A := by
  rw [← action_eq_rho,← action_eq_rho,← action_mul,← action_mul,Matrix.mul_one,Matrix.one_mul,h]

theorem right_inv (m k : ℕ) {A : Matrix (Fin r) (Fin s) ℂ} {B : Matrix (Fin s) (Fin r) ℂ}
    (h : A*B = 1) : action m k A A * action m k B B = 1 := by
  rw [← action_mul,h,action_eq_rho,rho_one]

theorem map_action (m k : ℕ) (A : Matrix (Fin r) (Fin s) ℂ) (σ : ℂ ≃+* ℂ) (h : A.map σ = A) :
    (action m k A A).map σ = action m k A A := by
  have hp (i j) : σ (pad A i j) = pad A i j := by
    cases i <;> cases j <;> simp only [pad,map_one,map_zero]
    exact congrFun (congrFun h _) _
  ext x y
  simp only [Matrix.map_apply,action,power,pairMap,map_prod,map_mul,hp]

end
end ZilberPink.Coordinates.Tensor.Rectangular
