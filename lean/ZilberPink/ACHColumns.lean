import ZilberPink.ACHPower
import ZilberPink.FlagSlice

/-!
# Determinant lines of filtration steps
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker

noncomputable section

variable {r k : ℕ} {a : Fin r → ℤ} {p : ℤ} {B C : Mat r} {e : Rows r k}

structure Select (a : Fin r → ℤ) (p : ℤ) (e : Rows r k) : Prop where
  injective : Function.Injective e
  range : ∀ i, i ∈ Set.range e ↔ p ≤ a i

theorem exists_select (a : Fin r → ℤ) (p : ℤ) : ∃ (k : ℕ) (e : Rows r k), Select a p e := by
  let V := {i // p ≤ a i}
  let E := (Fintype.equivFin V).symm
  refine ⟨Fintype.card V,Subtype.val ∘ E,Subtype.val_injective.comp E.injective,fun i => ?_⟩
  constructor
  · rintro ⟨j,rfl⟩; exact (E j).property
  intro h
  exact ⟨E.symm ⟨i,h⟩,congrArg Subtype.val (E.apply_symm_apply _)⟩

def columns (e : Rows r k) (B : Mat r) : Matrix (Fin r) (Fin k) ℂ := B.submatrix id e

def wedge (e : Rows r k) (B : Mat r) : Rows r k → ℂ := minors (columns e B)

theorem columns_mul (e : Rows r k) (B C : Mat r) : columns e (B * C) = B * columns e C := rfl

theorem wedge_mul (e : Rows r k) (B C : Mat r) : wedge e (B * C) = (power k B).mulVec (wedge e C) := by
  rw [wedge,columns_mul,minors_mul_left]
  rfl

theorem wedge_eq (e : Rows r k) (B : Mat r) : wedge e B = (power k B).mulVec (wedge e 1) := by
  rw [← wedge_mul,mul_one]

theorem wedge_level (a : Fin r → ℤ) (e : Rows r k) : OnLevel a (level a e) (wedge e 1) := by
  intro s hs
  unfold wedge minors
  rw [det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ : ∃ i, s (σ i) ≠ e i := by
    by_contra! hh
    exact hs ((Equiv.sum_comp σ (a ∘ s)).symm.trans (Finset.sum_congr rfl fun j _ => congrArg a (hh j)))
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [columns,hi]))

theorem Select.wedge_ne (he : Select a p e) (hB : B.det ≠ 0) : wedge e B ≠ 0 := by
  have hh : (columns e 1).submatrix e id = 1 := by
    ext i j
    simp [columns,one_apply,he.injective.eq_iff]
  intro h
  have hu := wedge_mul e B⁻¹ B
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),h,mulVec_zero] at hu
  have hz := congrFun hu e
  simp [wedge,minors,hh] at hz

theorem Select.wedge_pos {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (he : Select a p e) (hB : Polarized w a Q B) : 0 < value w Q (level a e) (wedge e B) := by
  rw [wedge_eq]
  exact value_pos hB (wedge_level a e) (he.wedge_ne (by simp))

theorem Select.columns_factor (he : Select a p e) (hB : B.det ≠ 0)
    (hc : step a C p ⊆ step a B p) : ∃ A : Mat k, columns e C = columns e B * A := by
  let N := B⁻¹ * C
  let A := N.submatrix e e
  have h (i j) (hi : i ∉ Set.range e) : N i (e j) = 0 := by
    have he' : p ≤ a (e j) := (he.range _).mp ⟨j,rfl⟩
    have hj : C.col (e j) ∈ step a C p := ⟨Pi.single (e j) 1,fun l hl => by
      have hn : l ≠ e j := fun h => hl (h.symm ▸ he')
      simp [hn],mulVec_single_one _ _⟩
    exact (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr hB) _ _).mp (hc hj) i (mt (he.range _).mpr hi)
  have hu : columns e N = columns e 1 * A := by
    ext i j
    change N i (e j) = ∑ l, (1 : Mat r) i (e l) * N (e l) (e j)
    by_cases hi : i ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hi
      simp [one_apply,he.injective.eq_iff]
    rw [h i j hi]
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [show i ≠ e t from fun ht => hi ⟨t,ht.symm⟩]
  refine ⟨A,?_⟩
  have hN : B * N = C := by unfold N; rw [← mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),one_mul]
  rw [← hN,columns_mul,hu,← Matrix.mul_assoc,← columns_mul,mul_one]

theorem Select.proportional (he : Select a p e) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hc : step a C p ⊆ step a B p) : ∃ c : ℂ, c ≠ 0 ∧ wedge e C = c • wedge e B := by
  obtain ⟨A,hA⟩ := he.columns_factor hB hc
  have hh : wedge e C = A.det • wedge e B := by simp only [wedge,hA,minors_mul_right]
  refine ⟨A.det,fun hz => he.wedge_ne hC ?_,hh⟩
  rw [hh,hz,zero_smul]

end
end ZilberPink.Coordinates.HodgeMinors
