import ZilberPink.ENWeightZero
import ZilberPink.Atlas

/-!
# Maps of weight-zero structures and their lattices

Intertwining the torus operators preserves each summand and hence
each filtration step. An integral left inverse certifies saturation
of the embedded lattice.
-/

namespace ZilberPink.Coordinates

variable {r s : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}

/-- A linear map respecting the pure weight-zero splitting. -/
def WeightZeroMap (A : Matrix (Fin s) (Fin r) ℂ) (a : Fin r → ℤ) (B : Mat r)
    (b : Fin s → ℤ) (C : Mat s) : Prop :=
  ∀ z : ℂ, z ≠ 0 → A * torusOperator 0 a B z = torusOperator 0 b C z * A

namespace WeightZeroMap

variable {A : Matrix (Fin s) (Fin r) ℂ}

theorem of_columns (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hv : ∀ j, (A * B).col j ∈ piece b C (a j)) : WeightZeroMap A a B b C := by
  intro z hz
  let d := fun j => z ^ a j * (star z) ^ (0 - a j)
  let T := torusOperator 0 b C z
  have hj : T * (A * B) = (A * B) * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h := (weightZero_piece_iff hC _ _).mp (hv j) z hz
    have he : (z / star z) ^ a j = d j := by
      unfold d
      rw [zero_sub, zpow_neg, div_zpow, div_eq_mul_inv]
    rw [he] at h
    exact (congrFun h i).trans (mul_comm _ _)
  change A * (B * Matrix.diagonal d * B⁻¹) = T * A
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, ← hj, Matrix.mul_assoc T,
    Matrix.mul_assoc A, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB), Matrix.mul_one]

theorem maps_piece (h : WeightZeroMap A a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0) (p : ℤ) :
    Set.MapsTo A.mulVec (piece a B p) (piece b C p) := by
  intro v hv
  apply (weightZero_piece_iff hC _ _).mpr
  intro z hz
  rw [Matrix.mulVec_mulVec, ← h z hz, ← Matrix.mulVec_mulVec,
    (weightZero_piece_iff hB _ _).mp hv z hz, Matrix.mulVec_smul]

theorem piece_iff (h : WeightZeroMap A a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hi : Function.Injective A.mulVec) (p : ℤ) (v : Vec r) :
    A.mulVec v ∈ piece b C p ↔ v ∈ piece a B p := by
  rw [weightZero_piece_iff hB, weightZero_piece_iff hC]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [Matrix.mulVec_mulVec, ← h z hz, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, hi.eq_iff]

theorem maps_step (h : WeightZeroMap A a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0) (p : ℤ) :
    Set.MapsTo A.mulVec (step a B p) (step b C p) := by
  rintro _ ⟨u, hu, rfl⟩
  have hc := isUnit_iff_ne_zero.mpr hC
  apply (mem_step_iff b C hc _ _).mpr
  intro i hi
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change ∑ j, (C⁻¹ * A * B) i j * u j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : p ≤ a j
  · have hv := h.maps_piece hB hC _ (column_in_piece a B j)
    have he := (mem_step_iff b C hc _ _).mp (piece_le_step hj hv) i hi
    rw [Matrix.mulVec_mulVec] at he
    change (C⁻¹ * A * B) i j = 0 at he
    rw [he, zero_mul]
  · rw [hu j hj, mul_zero]

end WeightZeroMap

structure IntegralEmbedding (r s : ℕ) where
  entry : Matrix (Fin r) (Fin s) ℤ
  retract : Matrix (Fin s) (Fin r) ℤ
  left_inv : retract * entry = 1

namespace IntegralEmbedding

variable (E : IntegralEmbedding r s)

def A : Matrix (Fin r) (Fin s) ℂ := E.entry.map (Int.castRingHom ℂ)

def L : Matrix (Fin s) (Fin r) ℂ := E.retract.map (Int.castRingHom ℂ)

@[simp] theorem LA : E.L * E.A = 1 := by
  rw [L, A, ← Matrix.map_mul, E.left_inv]
  simp

theorem leftInverse : Function.LeftInverse E.L.mulVec E.A.mulVec :=
  fun v => by rw [Matrix.mulVec_mulVec, E.LA, Matrix.one_mulVec]

theorem injective : Function.Injective E.A.mulVec := E.leftInverse.injective

theorem rational_A (σ : ℂ ≃+* ℂ) : E.A.map σ = E.A := by ext; simp [A]

theorem star_A (v : Vec s) : star (E.A.mulVec v) = E.A.mulVec (star v) := by
  have h : E.A.map (starRingEnd ℂ) = E.A := by ext; simp [A]
  funext i
  simpa only [h] using (starRingEnd ℂ).map_mulVec E.A v i

noncomputable def space : Submodule ℂ (Vec r) := E.A.mulVecLin.range

theorem mem_space (v : Vec s) : E.A.mulVec v ∈ E.space := ⟨v, rfl⟩

theorem project {v : Vec r} (hv : v ∈ E.space) : E.A.mulVec (E.L.mulVec v) = v := by
  obtain ⟨u, rfl⟩ := hv
  exact congrArg E.A.mulVec (E.leftInverse u)

def Compatible (a : Fin r → ℤ) (B : Mat r) (b : Fin s → ℤ) (C : Mat s) : Prop :=
  WeightZeroMap E.A b C a B

end IntegralEmbedding
end ZilberPink.Coordinates
