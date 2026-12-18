import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small integral generators for a complex kernel

Starting from coordinate vectors, eliminate a vector whenever it violates
a row equation. The other generators are updated using two-by-two minors.
The number of steps is bounded by the number of columns, even for an
infinite family of rows. We obtain a polynomial bound in the entry height.
-/

noncomputable section

namespace ZilberPink.IntegerKernel

variable {σ τ : Type} [Fintype τ]

/-- Kernel of an integral matrix acting on complex column vectors. -/
def kernel (A : Matrix σ τ ℤ) : Submodule ℂ (τ → ℂ) :=
  (A.map (Int.castRingHom ℂ)).mulVecLin.ker

private def cx (v : τ → ℤ) (j : τ) : ℂ := v j

private def row (A : Matrix σ τ ℤ) (i : σ) : (τ → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).comp (A.map (Int.castRingHom ℂ)).mulVecLin

private theorem row_cx (A : Matrix σ τ ℤ) (i : σ) (v : τ → ℤ) :
    row A i (cx v) = (A.mulVec v i : ℂ) :=
  (RingHom.map_mulVec (Int.castRingHom ℂ) A v i).symm

private def pivot (A : Matrix σ τ ℤ) (i : σ) (v w : τ → ℤ) (j : τ) : ℤ :=
  A.mulVec v i * w j - A.mulVec w i * v j

private def change (A : Matrix σ τ ℤ) (i : σ) (v : τ → ℤ) : (τ → ℂ) →ₗ[ℂ] (τ → ℂ) :=
  row A i (cx v) • LinearMap.id - (row A i).smulRight (cx v)

private theorem change_cx (A : Matrix σ τ ℤ) (i : σ) (v w : τ → ℤ) :
    change A i v (cx w) = cx (pivot A i v w) := by
  change row A i (cx v) • cx w - row A i (cx w) • cx v = _
  rw [row_cx, row_cx]
  ext j
  simp [cx, pivot]

private theorem row_bound {A : Matrix σ τ ℤ} {H B : ℝ} (hH : 0 ≤ H)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (i : σ) {v : τ → ℤ} (hv : ∀ j, |(v j : ℝ)| ≤ B) :
    |(A.mulVec v i : ℝ)| ≤ Fintype.card τ * H * B := by
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ j, |(A i j : ℝ) * (v j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : τ, H * B := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hA i j) (hv j) (abs_nonneg _) hH
    _ = _ := by simp [mul_assoc]

private theorem pivot_bound {A : Matrix σ τ ℤ} {H B : ℝ} (hH : 0 ≤ H)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (hB : 1 ≤ B) (hle : 2 * Fintype.card τ * H ≤ B)
    (i : σ) {v w : τ → ℤ} (hv : ∀ j, |(v j : ℝ)| ≤ B) (hw : ∀ j, |(w j : ℝ)| ≤ B)
    (j : τ) : |(pivot A i v w j : ℝ)| ≤ B ^ 3 := by
  have h₀ : 0 ≤ B := zero_le_one.trans hB
  have aux (v w : τ → ℤ) (h₁ : ∀ j, |(v j : ℝ)| ≤ B) (h₂ : ∀ j, |(w j : ℝ)| ≤ B) :
      |(A.mulVec v i : ℝ) * (w j : ℝ)| ≤ Fintype.card τ * H * B * B := by
    rw [abs_mul]
    exact mul_le_mul (row_bound hH hA i h₁) (h₂ j) (abs_nonneg _) (by positivity)
  simp only [pivot, Int.cast_sub, Int.cast_mul]
  calc
    _ ≤ |(A.mulVec v i : ℝ) * (w j : ℝ)| + |(A.mulVec w i : ℝ) * (v j : ℝ)| := abs_sub _ _
    _ ≤ _ := add_le_add (aux v w hv hw) (aux w v hw hv)
    _ = (2 * Fintype.card τ * H) * B ^ 2 := by ring
    _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = B ^ 3 := by ring

private def generated (S : Finset (τ → ℤ)) : Submodule ℂ (τ → ℂ) :=
  Submodule.span ℂ (cx '' (S : Set (τ → ℤ)))

private theorem eliminate {A : Matrix σ τ ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (n : ℕ) (S : Finset (τ → ℤ)) (hn : S.card ≤ n)
    (hS : kernel A ≤ generated S) (B : ℝ) (hB : 1 ≤ B) (hle : 2 * Fintype.card τ * H ≤ B)
    (hb : ∀ v ∈ S, ∀ j, |(v j : ℝ)| ≤ B) :
    ∃ T : Finset (τ → ℤ), generated T = kernel A ∧
      ∀ v ∈ T, ∀ j, |(v j : ℝ)| ≤ B ^ (3 ^ n : ℕ) := by
  classical
  by_cases h : ∀ v ∈ S, cx v ∈ kernel A
  · have hs : generated S ≤ kernel A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      exact h v hv
    refine ⟨S, hs.antisymm hS, fun v hv j => (hb v hv j).trans ?_⟩
    exact le_self_pow₀ hB (by positivity)
  · push Not at h
    obtain ⟨v, hv, hvk⟩ := h
    have hrow : ∃ i, row A i (cx v) ≠ 0 := by
      by_contra! he
      exact hvk (funext he)
    obtain ⟨i, hi⟩ := hrow
    let S' := (S.erase v).image (pivot A i v)
    have hlt : S'.card < n :=
      lt_of_lt_of_le (lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem hv)) hn
    have hs' : kernel A ≤ generated S' := by
      have hit : generated S ≤ (generated S').comap (change A i v) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨w, hw, rfl⟩
        change change A i v (cx w) ∈ generated S'
        by_cases he : w = v
        · subst w
          change row A i (cx v) • cx v - row A i (cx v) • cx v ∈ generated S'
          rw [sub_self]
          exact (generated S').zero_mem
        · rw [change_cx]
          exact Submodule.subset_span ⟨_, Finset.mem_image.mpr
            ⟨w, Finset.mem_erase.mpr ⟨he, hw⟩, rfl⟩, rfl⟩
      intro x hx
      have hh := hit (hS hx)
      change row A i (cx v) • x - row A i x • cx v ∈ generated S' at hh
      have he : row A i x = 0 := congrFun hx i
      rw [he, zero_smul, sub_zero] at hh
      exact ((generated S').smul_mem_iff hi).mp hh
    have hb' : ∀ w ∈ S', ∀ j, |(w j : ℝ)| ≤ B ^ 3 := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact pivot_bound hH hA hB hle i (hb v hv) (hb z (Finset.mem_of_mem_erase hz))
    have hB' : B ≤ B ^ 3 := le_self_pow₀ hB (by decide)
    cases n with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ n =>
      obtain ⟨T, hT, hbound⟩ := eliminate hH hA n S' (Nat.le_of_lt_succ hlt) hs'
        (B ^ 3) (hB.trans hB') (hle.trans hB') hb'
      refine ⟨T, hT, ?_⟩
      simpa only [pow_succ' 3 n, pow_mul] using hbound
termination_by n

private theorem extract {A : Matrix σ τ ℤ} {T : Finset (τ → ℤ)}
    (hT : generated T = kernel A) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℂ (kernel A))) ℂ (kernel A))
      (v : Fin (Module.finrank ℂ (kernel A)) → τ → ℤ),
      (∀ i, (b i).val = cx (v i)) ∧ ∀ i, v i ∈ T := by
  let S := {x : kernel A | ∃ v ∈ T, x.val = cx v}
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    have hm : generated T ≤ (Submodule.span ℂ S).map (kernel A).subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      have hv' : cx v ∈ kernel A := hT.le (Submodule.subset_span ⟨v, hv, rfl⟩)
      exact ⟨⟨cx v, hv'⟩, Submodule.subset_span ⟨v, hv, rfl⟩, rfl⟩
    intro x _
    obtain ⟨z, hz, he⟩ := hm (hT.ge x.property)
    exact (Subtype.ext he : z = x) ▸ hz
  let b := Module.Basis.ofSpan hS
  letI := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  have h : ∀ i, ∃ v ∈ T, (b.reindex e i).val = cx v := by
    intro i
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hS ⟨e.symm i, rfl⟩
  choose v hv he using h
  exact ⟨b.reindex e, v, he, hv⟩

/-- There is a complex basis with integer coordinates bounded in terms of the
number of columns and the maximum absolute value of the entries. -/
theorem bounded_basis (A : Matrix σ τ ℤ) (H : ℝ) (hH : 0 ≤ H)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ H) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℂ (kernel A))) ℂ (kernel A))
      (v : Fin (Module.finrank ℂ (kernel A)) → τ → ℤ),
      (∀ i j, (b i).val j = (v i j : ℂ)) ∧
      ∀ i j, |(v i j : ℝ)| ≤ ((1 + 2 * Fintype.card τ) * (1 + H)) ^ (3 ^ Fintype.card τ : ℕ) := by
  classical
  let B : ℝ := (1 + 2 * Fintype.card τ) * (1 + H)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right hH)
  have hle : 2 * Fintype.card τ * H ≤ B := mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (le_add_of_nonneg_left zero_le_one) hH (by positivity)
  let e (i : τ) : τ → ℤ := Pi.single i (1 : ℤ)
  let S := Finset.univ.image e
  have hs : kernel A ≤ generated S := by
    have h : Set.range (Pi.basisFun ℂ τ) ⊆ cx '' (S : Set (τ → ℤ)) := by
      rintro _ ⟨i, rfl⟩
      refine ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      ext j
      by_cases he : j = i <;> simp [cx, e, Pi.basisFun_apply, he]
    exact le_top.trans ((Pi.basisFun ℂ τ).span_eq.ge.trans (Submodule.span_mono h))
  have hb : ∀ v ∈ S, ∀ j, |(v j : ℝ)| ≤ B := by
    intro v hv j
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    refine le_trans ?_ hB
    by_cases he : j = i <;> simp [e, he]
  obtain ⟨T, hT, ht⟩ := eliminate hH hA (Fintype.card τ) S Finset.card_image_le hs B hB hle hb
  obtain ⟨b, v, he, hv⟩ := extract hT
  exact ⟨b, v, fun i j => congrFun (he i) j, fun i => ht _ (hv i)⟩

theorem uniform_basis (τ : Type) [Fintype τ] :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ (σ : Type) (A : Matrix σ τ ℤ) (H : ℝ), 0 ≤ H → (∀ i j, |(A i j : ℝ)| ≤ H) →
        ∃ (b : Module.Basis (Fin (Module.finrank ℂ (kernel A))) ℂ (kernel A))
          (v : Fin (Module.finrank ℂ (kernel A)) → τ → ℤ),
          (∀ i j, (b i).val j = (v i j : ℂ)) ∧ ∀ i j, |(v i j : ℝ)| ≤ C * (1 + H) ^ N := by
  refine ⟨(1 + 2 * Fintype.card τ : ℝ) ^ (3 ^ Fintype.card τ : ℕ), 3 ^ Fintype.card τ,
    by positivity, ?_⟩
  intro σ A H hH hA
  simpa only [mul_pow] using bounded_basis A H hH hA

end ZilberPink.IntegerKernel
