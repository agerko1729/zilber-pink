import ZilberPink.HodgeGrading
import ZilberPink.NegativeWeight
import ZilberPink.ProjectionTrace

/-!
# Projecting away the centralizer of the Hodge grading

A polynomial in the commutator with the grading projects onto
the entries between different Hodge indices. It therefore preserves
every ideal of a Lie algebra containing the grading.
-/

namespace ZilberPink.Coordinates.GradeProjection

open Set Module

variable {r : ℕ}

noncomputable def bracket (A : Mat r) : Mat r →ₗ[ℂ] Mat r where
  toFun T := A * T - T * A
  map_add' _ _ := by simp [mul_add, add_mul, add_sub_add_comm]
  map_smul' _ _ := by simp [smul_sub]

variable {B : Mat r} (w : ℤ) (a : Fin r → ℤ)

theorem bracket_coord (hb : B.det ≠ 0) (T : Mat r) (i j : Fin r) :
    sandwich B⁻¹ B (bracket (grade w a B) T) i j =
      ((2 * (a i - a j) : ℤ) : ℂ) * sandwich B⁻¹ B T i j := by
  let D := Matrix.diagonal (fun j => ((2 * a j - w : ℤ) : ℂ))
  have e := B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hb)
  have h : sandwich B⁻¹ B (bracket (grade w a B) T) =
      D * (sandwich B⁻¹ B T) - (sandwich B⁻¹ B T) * D := by
    change B⁻¹ * (B * D * B⁻¹ * T - T * (B * D * B⁻¹)) * B =
      D * (B⁻¹ * T * B) - (B⁻¹ * T * B) * D
    simp only [mul_sub, sub_mul, mul_assoc, e, mul_one]
    rw [← mul_assoc B⁻¹ B, e, one_mul]
  rw [h, Matrix.sub_apply]
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast
  ring

private noncomputable def cut (A : Mat r) : List ℤ → Mat r →ₗ[ℂ] Mat r
  | [] => LinearMap.id
  | d :: l => (LinearMap.id - (d : ℂ)⁻¹ • bracket A).comp (cut A l)

private theorem cut_cons (A : Mat r) (d : ℤ) (l : List ℤ) (T : Mat r) :
    cut A (d :: l) T = cut A l T - (d : ℂ)⁻¹ • bracket A (cut A l T) := rfl

private theorem cut_coord (hb : B.det ≠ 0) (T : Mat r) (i j : Fin r) (l : List ℤ)
    (hl : 2 * (a i - a j) ∈ l ∨ a i = a j) :
    sandwich B⁻¹ B (cut (grade w a B) l T) i j =
      if a i = a j then sandwich B⁻¹ B T i j else 0 := by
  induction l with
  | nil => simp [cut, hl.resolve_left (by simp)]
  | cons d l ih =>
    rw [cut_cons, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, bracket_coord w a hb]
    by_cases h : a i = a j
    · rw [ih (Or.inr h)]
      simp [h]
    · rw [if_neg h]
      rcases List.mem_cons.mp (hl.resolve_right h) with hd | hd
      · have hn : (d : ℂ) ≠ 0 := by
          exact_mod_cast (show d ≠ 0 by omega)
        rw [hd, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, sub_self]
      · rw [ih (Or.inl hd), if_neg h, mul_zero, mul_zero, sub_zero]

private noncomputable def shifts : List ℤ :=
  (Finset.univ.image (fun s : Fin r × Fin r => 2 * (a s.1 - a s.2))).toList

/-- Projection to the off-diagonal blocks for a fixed grading. -/
noncomputable def off (B : Mat r) : Mat r →ₗ[ℂ] Mat r :=
  LinearMap.id - cut (grade w a B) (shifts a)

theorem entry (hb : B.det ≠ 0) (T : Mat r) (i j : Fin r) :
    sandwich B⁻¹ B (off w a B T) i j =
      if a i = a j then 0 else sandwich B⁻¹ B T i j := by
  have hl : 2 * (a i - a j) ∈ shifts a :=
    Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  rw [off, LinearMap.sub_apply, LinearMap.id_apply, map_sub, Matrix.sub_apply,
    cut_coord w a hb T i j _ (Or.inl hl)]
  split <;> simp

theorem fixed (hb : B.det ≠ 0) {T : Mat r}
    (hT : ∀ i j, a i = a j → (B⁻¹ * T * B) i j = 0) : off w a B T = T := by
  apply sandwich_inj (isUnit_iff_ne_zero.mpr hb)
  ext i j
  rw [entry w a hb]
  split
  · exact (hT _ _ (by assumption)).symm
  · rfl

theorem zero_blocks (hb : B.det ≠ 0) (T : Mat r) (i j : Fin r) (h : a i = a j) :
    (B⁻¹ * off w a B T * B) i j = 0 := (entry w a hb T i j).trans (if_pos h)

theorem mem (U : Submodule ℂ (Mat r)) (hU : ∀ X ∈ U, bracket (grade w a B) X ∈ U)
    {T : Mat r} (hT : T ∈ U) : off w a B T ∈ U := by
  have h (l : List ℤ) : cut (grade w a B) l T ∈ U := by
    induction l with
    | nil => exact hT
    | cons d l ih => exact U.sub_mem ih (U.smul_mem _ (hU _ ih))
  exact U.sub_mem hT (h _)

variable {P : Type*} [TopologicalSpace P] {S : Set P} {D : P → Mat r}

theorem continuous (hc : ContinuousOn (fun t => grade w a (D t)) S) (T : Mat r) :
    ContinuousOn (fun t => off w a (D t) T) S := by
  have h (l : List ℤ) : ContinuousOn (fun t => cut (grade w a (D t)) l T) S := by
    induction l with
    | nil => exact continuousOn_const
    | cons d l ih =>
      exact ih.sub (((hc.mul ih).sub (ih.mul hc)).const_smul (d : ℂ)⁻¹)
  exact continuousOn_const.sub (h _)

/-- The dimension of the off-block image in each invariant subspace
is constant on any connected family with continuous grading. -/
theorem dim_constant (U : Submodule ℂ (Mat r)) (hS : IsPreconnected S)
    (hc : ContinuousOn (fun t => grade w a (D t)) S) (hb : ∀ t ∈ S, (D t).det ≠ 0)
    (hU : ∀ t ∈ S, ∀ X ∈ U, bracket (grade w a (D t)) X ∈ U)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    finrank ℂ (U.map (off w a (D x))) = finrank ℂ (U.map (off w a (D y))) := by
  have h := rank_constant_of_projection U (fun t => off w a (D t)) hS
    (fun t ht T => fixed w a (hb t ht) (zero_blocks w a (hb t ht) T))
    (fun t ht _ hT => mem w a U (hU t ht) hT)
    (fun T i j => (continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn (continuous w a hc T))) hx hy
  have h₁ := Filtered.map_add_kernel (off w a (D x)) U
  have h₂ := Filtered.map_add_kernel (off w a (D y)) U
  dsimp only [Filtered.rank] at h
  omega

/-- Containment of all off-block directions in a smaller invariant
space persists along a connected parameter set. -/
theorem persists {N L : Submodule ℂ (Mat r)} (hNL : N ≤ L) (hS : IsPreconnected S)
    (hc : ContinuousOn (fun t => grade w a (D t)) S) (hb : ∀ t ∈ S, (D t).det ≠ 0)
    (hN : ∀ t ∈ S, ∀ X ∈ N, bracket (grade w a (D t)) X ∈ N)
    (hL : ∀ t ∈ S, ∀ X ∈ L, bracket (grade w a (D t)) X ∈ L)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (h₀ : ∀ T ∈ L, (∀ i j, a i = a j → ((D x)⁻¹ * T * D x) i j = 0) → T ∈ N)
    {T : Mat r} (hT : T ∈ L) (hzero : ∀ i j, a i = a j → ((D y)⁻¹ * T * D y) i j = 0) :
    T ∈ N := by
  have he : N.map (off w a (D x)) = L.map (off w a (D x)) := by
    refine le_antisymm (Submodule.map_mono hNL) ?_
    rintro _ ⟨X, hX, rfl⟩
    have hz := zero_blocks w a (hb x hx) X
    exact ⟨_, h₀ _ (mem w a _ (hL x hx) hX) hz, fixed w a (hb x hx) hz⟩
  have hy' : N.map (off w a (D y)) = L.map (off w a (D y)) := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono hNL)
    rw [← dim_constant w a N hS hc hb hN hx hy, ← dim_constant w a L hS hc hb hL hx hy, he]
  have ht : T ∈ N.map (off w a (D y)) := by
    rw [hy']
    exact ⟨T, hT, fixed w a (hb y hy) hzero⟩
  obtain ⟨R, hR, rfl⟩ := ht
  exact mem w a _ (hN y hy) hR

end ZilberPink.Coordinates.GradeProjection
