import ZilberPink.ACEAction

/-!
# Short equations for the integral Hodge vectors

The generating matrices need not come from group elements.
Their common eigenvalue on a nonzero integral eigenspace
is integral, even if the matrices are singular.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r m k H : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem HasShortAction.hodge_kernel (h : HasShortAction (pointGroup w a B) m k H)
    (hB : Polarized w a Q B) (p : ℤ) :
    ∃ (J : Type) (M : Matrix J (Word r m k) ℤ),
      (∀ s t, ‖(M s t : ℂ)‖ ≤ 1 + (1 + Fintype.card (Word r m k) : ℕ) * (H:ℝ)) ∧
      ∀ u, u ∈ hodgeVectors w a B m k p ↔ IntegralVec u ∧ u ∈ IntegerKernel.kernel M := by
  have hH : 0 ≤ (H:ℝ) := Nat.cast_nonneg _
  classical
  let W := Word r m k
  by_cases he : ∃ v ∈ hodgeVectors w a B m k p, v ≠ 0
  swap
  · push Not at he
    refine ⟨W, 1, ?_, fun u => ?_⟩
    · intro s t
      apply le_trans (b := 1) _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hH))
      by_cases h : s = t <;> simp [Matrix.one_apply, h]
    · change _ ↔ IntegralVec u ∧ ((1 : Matrix W W ℤ).map (Int.castRingHom ℂ)).mulVec u = 0
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      refine ⟨fun h => ⟨h.1, he u h⟩, ?_⟩
      rintro ⟨hi, rfl⟩
      exact ⟨hi, by simp [Balanced], by simp [HomogeneousWeight]⟩
  obtain ⟨v, hv, hn⟩ := he
  obtain ⟨I,A,hA,hs⟩ := h
  let F : ℝ := H
  choose c hc using fun i : I => scalar_of_hodge_span hB.basis hv hn
    (hs.le (Submodule.subset_span (mem_range_self i)))
  have hi (i : I) : (∃ z : ℤ, (z : ℂ) = c i) ∧ ‖c i‖ ≤ Fintype.card W * F :=
    integral_eigenvalue_bound (M := (A i).map (Int.castRingHom ℂ))
      (fun s t => ⟨A i s t, rfl⟩) (hA i) hv.1 hn (hc i v hv)
  choose b hb using fun i => (hi i).1
  have hb' (i) : ‖(b i : ℂ)‖ ≤ Fintype.card W * F := by rw [hb]; exact (hi i).2
  have hF : 0 ≤ F := hH
  obtain ⟨M, hM, hm⟩ := joint_kernel (fun s : W => w * degree s ≠ p) A b hF
    (mul_nonneg (Nat.cast_nonneg _) hF) hA hb'
  refine ⟨_, M, fun s t => (hM s t).trans_eq ?_, fun u => ?_⟩
  · simp only [Nat.cast_add, Nat.cast_one, F, W]
    ring
  · rw [hm]
    constructor
    · intro hu
      refine ⟨hu.1, fun s hh => ?_, fun i => ?_⟩
      · by_contra hz
        exact hh (hu.2.2 s hz)
      · rw [hb]
        exact hc i u hu
    · rintro ⟨hu, hw, he⟩
      refine ⟨hu,balanced_of_action_span hB hu (fun _ ht => hs.ge (Submodule.subset_span ht)) ?_,fun s hh => ?_⟩
      · rintro _ ⟨i,rfl⟩
        exact ⟨b i,he i⟩
      · by_contra hz
        exact hh (hw s hz)

end ZilberPink.Coordinates.Tensor
