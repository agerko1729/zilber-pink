import ZilberPink.ENAction
import ZilberPink.MTFiltration

/-!
# The endomorphism filtration

On matrices the step of index `p` consists of maps sending every
original step of index `q` into the step of index `q+p`.
-/

namespace ZilberPink.Coordinates.EndHodge

open Segre

variable {r : ℕ}

section

variable {K : Type*}

def unpack (v : Fin (r * r) → K) : Matrix (Fin r) (Fin r) K := fun i j => v (index i j)

def pack (T : Matrix (Fin r) (Fin r) K) (i : Fin (r * r)) : K :=
  T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem pack_index (T : Matrix (Fin r) (Fin r) K) (i j : Fin r) :
    pack T (index i j) = T i j := by simp [pack, index]

@[simp] theorem unpack_pack (T : Matrix (Fin r) (Fin r) K) : unpack (pack T) = T :=
  Matrix.ext (pack_index T)

@[simp] theorem pack_unpack (v : Fin (r * r) → K) : pack (unpack v) = v := by
  funext k
  obtain ⟨i,j,rfl⟩ := exists_index k
  exact pack_index _ _ _

theorem unpack_mulVec [CommRing K] (A C : Matrix (Fin r) (Fin r) K) (v : Fin (r * r) → K) :
    unpack ((pair A C).mulVec v) = A * unpack v * C := by
  ext i j
  change ∑ k, pair A C (index i j) k * v k = (A * unpack v * C) i j
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, mul_assoc]
  change ∑ k, ∑ l, pair A C (index i j) (index k l) * v (index k l) = _
  simp only [pair_index, Matrix.mul_apply, Finset.mul_sum, unpack]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

end

variable {a : Fin r → ℤ} {B C : Mat r}

theorem step_iff (hB : B.det ≠ 0) (p : ℤ) (v : Vec (r * r)) :
    v ∈ step (label a) (action B) p ↔ unpack v ∈ endFiltration a B p := by
  have he (i j : Fin r) : (action B)⁻¹.mulVec v (index i j) = sandwich B⁻¹ B (unpack v) i j := by
    rw [← action_inv hB, action, B.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hB)]
    exact congrFun (congrFun (unpack_mulVec B⁻¹ B v) i) j
  rw [mem_step_iff _ _ (isUnit_iff_ne_zero.mpr (action_det_ne hB)), mem_endFiltration_iff hB]
  constructor
  · intro h i j hij
    rw [← he]
    apply h
    rw [label_index]
    omega
  · intro h k hk
    obtain ⟨i,j,rfl⟩ := exists_index k
    rw [label_index] at hk
    exact (he i j).trans (h i j (by omega))

theorem step_eq (hB : B.det ≠ 0) (hC : C.det ≠ 0) (he : ∀ q, step a B q = step a C q) (p : ℤ) :
    step (label a) (action B) p = step (label a) (action C) p := by
  ext v
  rw [step_iff hB, step_iff hC]
  simp only [endFiltration, he]

end ZilberPink.Coordinates.EndHodge
