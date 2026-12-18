import ZilberPink.HodgeEigenspace
import ZilberPink.IntegerKernel
import ZilberPink.IntegralEigenvalue

/-!
# Small integer equations for Hodge vectors

Write the joint eigenvector conditions for a spanning family
of the point Lie algebra and add the vanishing coordinates
required by homogeneity. The eigenvalues are integral and
bounded independently of the choice of a nonzero Hodge vector.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

private theorem joint_kernel {W I : Type} [Fintype W] (P : W → Prop)
    (A : I → Matrix W W ℤ) (b : I → ℤ) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hA : ∀ i s t, ‖(A i s t : ℂ)‖ ≤ H) (hb : ∀ i, ‖(b i : ℂ)‖ ≤ K) :
    ∃ M : Matrix (W ⊕ (I × W)) W ℤ,
      (∀ s t, ‖(M s t : ℂ)‖ ≤ 1 + H + K) ∧
      ∀ u, u ∈ IntegerKernel.kernel M ↔
        (∀ s, P s → u s = 0) ∧ ∀ i, ((A i).map (Int.castRingHom ℂ)).mulVec u = (b i : ℂ) • u := by
  classical
  let M : Matrix (W ⊕ (I × W)) W ℤ := Sum.elim
    (fun s t => if P s then if t = s then 1 else 0 else 0)
    (fun j t => A j.1 j.2 t - if t = j.2 then b j.1 else 0)
  refine ⟨M, ?_, fun u => ?_⟩
  · rintro (s | ⟨i, s⟩) t
    · change ‖((if P s then if t = s then 1 else 0 else 0 : ℤ) : ℂ)‖ ≤ _
      split_ifs <;> simp only [Int.cast_one, norm_one, Int.cast_zero, norm_zero] <;> linarith
    · change ‖((A i s t - if t = s then b i else 0 : ℤ) : ℂ)‖ ≤ _
      rw [Int.cast_sub]
      apply (norm_sub_le _ _).trans
      have h : ‖((if t = s then b i else 0 : ℤ) : ℂ)‖ ≤ K := by
        split
        · exact hb i
        · simpa using hK
      linarith only [h, hA i s t]
  · let L := (M.map (Int.castRingHom ℂ)).mulVec u
    have h₁ (s : W) : L (Sum.inl s) = if P s then u s else 0 := by
      change (∑ t, ((if P s then if t = s then 1 else 0 else 0 : ℤ) : ℂ) * u t) = _
      by_cases h : P s <;> simp [h, apply_ite]
    have h₂ (i : I) (s : W) : L (Sum.inr (i, s)) =
        ((A i).map (Int.castRingHom ℂ)).mulVec u s - (b i : ℂ) * u s := by
      change (∑ t, ((A i s t - if t = s then b i else 0 : ℤ) : ℂ) * u t) =
        (∑ t, (A i s t : ℂ) * u t) - (b i : ℂ) * u s
      simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      simp [apply_ite]
    change L = 0 ↔ _
    constructor
    · intro he
      refine ⟨fun s hs => ?_, fun i => ?_⟩
      · simpa only [he, Pi.zero_apply, if_pos hs] using (h₁ s).symm
      · funext s
        exact sub_eq_zero.mp ((h₂ i s).symm.trans (congrFun he _))
    · rintro ⟨hu, he⟩
      funext j
      rcases j with s | ⟨i, s⟩
      · rw [h₁]
        split
        · exact hu s ‹P s›
        · rfl
      · rw [h₂, he, Pi.smul_apply, smul_eq_mul, sub_self]
        rfl

variable {r m k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ} {I : Type}

/-- The eigenvalue bound is the row length times the entry bound
for an infinitesimal tensor action. -/
noncomputable def hodgeMatrixFactor (r m k : ℕ) : ℕ :=
  (1 + Fintype.card (Word r m k)) * (r * r * (k * m))

/-- Equality is asserted on integral vectors. The kernel has a
complex basis of integral vectors, by integer elimination. -/
theorem exists_integral_hodge_kernel (hB : Polarized w a Q B) (m k : ℕ) (p : ℤ)
    (T : I → Matrix (Fin r) (Fin r) ℤ)
    (hs : Submodule.span ℂ (range (fun i => (T i).map (Int.castRingHom ℂ))) =
      lieSpace (rational_pointGroup w a B hB.basis))
    {H : ℝ} (hH : 0 ≤ H) (hT : ∀ i s t, ‖(T i s t : ℂ)‖ ≤ H) :
    ∃ (J : Type) (M : Matrix J (Word r m k) ℤ),
      (∀ s t, ‖(M s t : ℂ)‖ ≤ 1 + hodgeMatrixFactor r m k * H) ∧
      ∀ u, u ∈ hodgeVectors w a B m k p ↔ IntegralVec u ∧ u ∈ IntegerKernel.kernel M := by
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
  let F : ℝ := (r * r * (k * m) : ℕ) * H
  choose A hA hd using fun i => exists_integral_tensor_derivative m k (T i) (hT i)
  have hX (i) : (T i).map (Int.castRingHom ℂ) ∈ lieSpace (rational_pointGroup w a B hB.basis) :=
    hs.le (Submodule.subset_span (mem_range_self i))
  choose c hc using fun i => common_eigenvalue_of_hodgeVectors hB.basis hv hn (hX i) (hd i)
  have hi (i : I) : (∃ z : ℤ, (z : ℂ) = c i) ∧ ‖c i‖ ≤ Fintype.card W * F :=
    integral_eigenvalue_bound (M := (A i).map (Int.castRingHom ℂ))
      (fun s t => ⟨A i s t, rfl⟩) (hA i) hv.1 hn (hc i v hv)
  choose b hb using fun i => (hi i).1
  have hb' (i) : ‖(b i : ℂ)‖ ≤ Fintype.card W * F := by rw [hb]; exact (hi i).2
  have hF : 0 ≤ F := mul_nonneg (Nat.cast_nonneg _) hH
  obtain ⟨M, hM, hm⟩ := joint_kernel (fun s : W => w * degree s ≠ p) A b hF
    (mul_nonneg (Nat.cast_nonneg _) hF) hA hb'
  refine ⟨_, M, fun s t => (hM s t).trans_eq ?_, fun u => ?_⟩
  · simp only [hodgeMatrixFactor, Nat.cast_mul, Nat.cast_add, Nat.cast_one, F, W]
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
      refine ⟨hu, balanced_of_lie_span hB _ hs.ge hu ?_, fun s hh => ?_⟩
      · intro i
        refine ⟨b i, fun j => ?_⟩
        have ht := hd i u j
        rw [he i] at ht
        exact ht
      · by_contra hz
        exact hh (hw s hz)

end ZilberPink.Coordinates.Tensor
