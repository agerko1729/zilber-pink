import ZilberPink.RationalLieSpace
import ZilberPink.FlagEquationDegree

/-!
# Linearization of the integral line detector

At the identity the differential of each entry of the tensor
representation has integral coefficients of size at most the
number of slots. The infinitesimal line condition therefore
has integer equations quadratic in the detecting vector.
The exponential flow proves that their kernel is the arc Lie
algebra of the rational group.
-/

namespace ZilberPink.Coordinates.Tensor

open Filter
open scoped Topology

variable {r m k : ℕ}

private abbrev Entry (r : ℕ) := Fin r × Fin r

private noncomputable def value (v : Entry r → ℤ) (X : Mat r) : ℂ :=
  ∑ i, (v i : ℂ) * X i.1 i.2

private def HasLinear (f : Mat r → ℂ) (n : ℕ) : Prop :=
  ∃ (a : ℤ) (b : Entry r → ℤ), f 1 = a ∧ ‖(a : ℂ)‖ ≤ 1 ∧ (∀ i, ‖(b i : ℂ)‖ ≤ n) ∧
    ∀ X : Mat r, HasDerivAt (fun t => f (expFlow X t)) (value b X) 0

namespace HasLinear

private theorem const (a : ℤ) (ha : ‖(a : ℂ)‖ ≤ 1) (n : ℕ) :
    HasLinear (fun _ : Mat r => (a : ℂ)) n :=
  ⟨a, 0, rfl, ha, by simp, fun X => by simpa [value] using hasDerivAt_const (0 : ℝ) (a : ℂ)⟩

private theorem zero (n : ℕ) : HasLinear (fun _ : Mat r => 0) n := by
  simpa only [Int.cast_zero] using const (r := r) 0 (by simp) n

private theorem one (n : ℕ) : HasLinear (fun _ : Mat r => 1) n := by
  simpa only [Int.cast_one] using const (r := r) 1 (by simp) n

private theorem entry (i j : Fin r) : HasLinear (fun X : Mat r => X i j) 1 := by
  let b : Entry r → ℤ := fun t => if t = (i, j) then 1 else 0
  refine ⟨if i = j then 1 else 0, b, ?_, ?_, ?_, ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · split <;> simp
  · intro t
    unfold b
    split <;> simp
  · intro X
    have h : value b X = X i j := by simp [value, b, apply_ite]
    rw [h]
    exact expFlow_deriv X i j

private theorem mul {f g : Mat r → ℂ} (hf : HasLinear f m) (hg : HasLinear g k) :
    HasLinear (fun X => f X * g X) (m + k) := by
  obtain ⟨a, b, hf, ha, hb, hd⟩ := hf
  obtain ⟨c, d, hg, hc, hd', he⟩ := hg
  let v := fun i => b i * c + a * d i
  refine ⟨a * c, v, by simp only [hf, hg, Int.cast_mul], ?_, ?_, ?_⟩
  · rw [Int.cast_mul, norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hc
  · intro i
    simp only [v, Int.cast_add, Int.cast_mul, Nat.cast_add]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hc).trans (hb i))
      ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (hd' i))
  · intro X
    have h : value v X = value b X * (c : ℂ) + (a : ℂ) * value d X := by
      simp only [value, v, Int.cast_add, Int.cast_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h]
    simpa only [expFlow_zero, hf, hg] using (hd X).fun_mul (he X)

private theorem prod {I : Type} (s : Finset I) {f : I → Mat r → ℂ}
    (h : ∀ i, HasLinear (f i) m) : HasLinear (fun X => ∏ i ∈ s, f i X) (s.card * m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (r := r) 0
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm] using (h i).mul ih

private theorem rho_entry (i j : Word r m k) : HasLinear (fun X => rho m k X i j) (k * m) := by
  have hp (s t : Option (Fin r)) : HasLinear (fun X => pad X s t) 1 := by
    cases s <;> cases t
    · exact one 1
    · exact zero 1
    · exact zero 1
    · exact entry _ _
  have hb (s t : Slot r m × Slot r m) : HasLinear (fun X => Stack.block (act m X) s t) m := by
    unfold Stack.block
    split
    · simpa only [Finset.card_univ, Fintype.card_fin, mul_one, act] using
        prod Finset.univ (fun l => hp (s.1 l) (t.1 l))
    · exact zero m
  simpa only [rho, Plucker.power, Finset.card_univ, Fintype.card_fin] using
    prod Finset.univ (fun l => hb (i l) (j l))

end HasLinear

private theorem component_linear {v : Word r m k → ℂ} (hi : IntegralVec v)
    {H : ℝ} (hb : ∀ i, ‖v i‖ ≤ H) (i : Word r m k) :
    ∃ b : Entry r → ℤ, (∀ j, ‖(b j : ℂ)‖ ≤ Fintype.card (Word r m k) * (↑(k * m) : ℝ) * H) ∧
      ∀ X : Mat r, HasDerivAt (fun t => (rho m k (expFlow X t)).mulVec v i) (value b X) 0 := by
  choose a b ha ha' hc hd using HasLinear.rho_entry i
  choose u hu using hi
  let B := fun j => ∑ t, b t j * u t
  refine ⟨B, ?_, ?_⟩
  · intro j
    simp only [B, Int.cast_sum, Int.cast_mul, hu]
    calc
      _ ≤ ∑ t, ‖(b t j : ℂ) * v t‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Word r m k, (↑(k * m) : ℝ) * H := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hc _ _) (hb _) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  · intro X
    have he : value B X = ∑ t, value (b t) X * v t := by
      simp only [value, B, Int.cast_sum, Int.cast_mul, hu, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
    rw [he]
    exact HasDerivAt.fun_sum fun t _ => (hd t X).mul_const _

variable {G : Set (Mat r)}

theorem LineDetector.mem_lieSpace_iff (D : LineDetector G) (hG : RationalGroup G) (X : Mat r) :
    X ∈ lieSpace hG ↔ ∃ c : ℂ, ∀ i, HasDerivAt
      (fun t => (rho D.m D.k (expFlow X t)).mulVec D.v i) (c * D.v i) 0 := by
  have hd : (fun i j => deriv (fun t => expFlow X t i j) 0) = X :=
    Matrix.ext fun i j => (expFlow_deriv X i j).deriv
  constructor
  · intro h
    apply D.hasDerivAt_of_lie (expFlow_zero X) (fun i j => (expFlow_deriv X i j).differentiableAt)
    rwa [hd]
  · rintro ⟨c, hc⟩
    have hm (t : ℝ) : expFlow X t ∈ G := by
      have hi : expFlow X (-t) * expFlow X t = 1 := by
        rw [← expFlow_add, neg_add_cancel, expFlow_zero]
      apply (D.detects _).mpr
      refine ⟨Matrix.det_ne_zero_of_left_inverse hi, Complex.exp ((t : ℂ) * c), Complex.exp_ne_zero _, ?_⟩
      exact flow_eigenvector (fun t => rho D.m D.k (expFlow X t))
        (by simp only [expFlow_zero, rho_one]) (fun s t => by simp only [expFlow_add, rho_mul]) D.v c hc t
    have ht := hG.real_deriv_mem_lie (expFlow_zero X) (Filter.Eventually.of_forall hm) (expFlow_analytic X)
    rw [hd] at ht
    exact ht

/-- The row count is fixed once the format is fixed. The variable
columns correspond to matrix entries. -/
theorem LineDetector.exists_integral_lie_matrix (D : LineDetector G) (hG : RationalGroup G)
    {H : ℝ} (hn : 0 ≤ H) (hb : ∀ i, ‖D.v i‖ ≤ H) :
    ∃ A : Matrix (Word r D.m D.k × Word r D.m D.k) (Fin r × Fin r) ℤ,
      (∀ i j, ‖(A i j : ℂ)‖ ≤ 2 * Fintype.card (Word r D.m D.k) * (↑(D.k * D.m) : ℝ) * H ^ 2) ∧
      ∀ X : Mat r, X ∈ lieSpace hG ↔ (A.map (Int.castRingHom ℂ)).mulVec (Stack.flatten X) = 0 := by
  choose b hbm hd using component_linear D.integral hb
  choose u hu using D.integral
  let J := Word r D.m D.k
  let A : Matrix (J × J) (Entry r) ℤ := fun i j => b i.1 j * u i.2 - b i.2 j * u i.1
  let C : ℝ := Fintype.card J * (↑(D.k * D.m) : ℝ)
  have hv (i j : J) (s : Entry r) : ‖(b i s : ℂ) * D.v j‖ ≤ C * H * H := by
    rw [norm_mul]
    exact mul_le_mul (hbm _ _) (hb _) (norm_nonneg _) (by positivity)
  refine ⟨A, ?_, fun X => ?_⟩
  · rintro ⟨i, j⟩ s
    simp only [A, Int.cast_sub, Int.cast_mul, hu]
    refine ((norm_sub_le _ _).trans (add_le_add (hv i j s) (hv j i s))).trans_eq ?_
    unfold C J
    ring
  · have he (i j : J) : (A.map (Int.castRingHom ℂ)).mulVec (Stack.flatten X) (i, j) =
        value (b i) X * D.v j - value (b j) X * D.v i := by
      change (∑ s : Entry r, (A (i, j) s : ℂ) * X s.1 s.2) = _
      simp only [A, value, Int.cast_sub, Int.cast_mul, hu, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [D.mem_lieSpace_iff hG X]
    constructor
    · rintro ⟨c, hc⟩
      funext ⟨i, j⟩
      rw [he, (hd i X).unique (hc i), (hd j X).unique (hc j), mul_right_comm, sub_self]
      rfl
    · intro h
      obtain ⟨j, hj⟩ : ∃ j, D.v j ≠ 0 := by
        by_contra! hz
        exact D.ne (funext hz)
      refine ⟨value (b j) X / D.v j, fun i => ?_⟩
      have hv := congrFun h (i, j)
      rw [he, Pi.zero_apply, sub_eq_zero] at hv
      rw [div_mul_eq_mul_div, ← hv, mul_div_cancel_right₀ _ hj]
      exact hd i X

/-- The infinitesimal tensor action of an integral matrix is itself
integral, with entries bounded linearly in the size of the matrix. -/
theorem exists_integral_tensor_derivative (m k : ℕ) (T : Matrix (Fin r) (Fin r) ℤ)
    {H : ℝ} (hb : ∀ i j, ‖(T i j : ℂ)‖ ≤ H) :
    ∃ A : Matrix (Word r m k) (Word r m k) ℤ,
      (∀ i j, ‖(A i j : ℂ)‖ ≤ (r * r * (k * m) : ℕ) * H) ∧
      ∀ v i, HasDerivAt (fun t => (rho m k (expFlow (T.map (Int.castRingHom ℂ)) t)).mulVec v i)
        ((A.map (Int.castRingHom ℂ)).mulVec v i) 0 := by
  choose a b ha ha' hc hd using HasLinear.rho_entry (r := r) (m := m) (k := k)
  let X := T.map (Int.castRingHom ℂ)
  let A : Matrix (Word r m k) (Word r m k) ℤ := fun i j => ∑ s, b i j s * T s.1 s.2
  have he (i j : Word r m k) : (A i j : ℂ) = value (b i j) X := by
    simp only [A, Int.cast_sum, Int.cast_mul]
    rfl
  refine ⟨A, ?_, fun v i => ?_⟩
  · intro i j
    simp only [A, Int.cast_sum, Int.cast_mul]
    calc
      _ ≤ ∑ s, ‖(b i j s : ℂ) * (T s.1 s.2 : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Entry r, (↑(k * m) : ℝ) * H := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hc _ _ _) (hb _ _) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp [Entry, mul_assoc]
  · change HasDerivAt _ (∑ j, (A i j : ℂ) * v j) 0
    simp only [he]
    exact HasDerivAt.fun_sum fun j _ => (hd i j X).mul_const _

end ZilberPink.Coordinates.Tensor
