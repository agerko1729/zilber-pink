import ZilberPink.QPBox
import ZilberPink.NumberFieldPolynomial

/-!
# Bounds with a common denominator

Track a common integral denominator and the sizes of the
conjugates separately. With a common denominator, addition
costs at most one extra bit in the bound for the conjugates.
-/

namespace ZilberPink.Separation

abbrev CoeffField := IntermediateField ℚ ℂ

def Clear (L : CoeffField) (N H : ℕ) (z : ℂ) : Prop :=
  ∃ x : L, (x : ℂ) = z ∧ IsIntegral ℤ ((N : L) * x) ∧
    ∀ σ : L →+* ℂ, ‖σ x‖ ≤ (2 : ℝ)^H

namespace Clear

variable {L J : CoeffField} {N M H D : ℕ} {x y : ℂ}

private theorem integral_nat (n : ℕ) : IsIntegral ℤ (n : L) := by
  simpa using isIntegral_algebraMap (A := L) (x := (n : ℤ))

theorem mono (h : Clear L N H x) (hk : H ≤ D) : Clear L N D x := by
  obtain ⟨v,he,hi,hv⟩ := h
  exact ⟨v,he,hi,fun σ => (hv σ).trans (pow_le_pow_right₀ (by norm_num) hk)⟩

theorem of_dvd (h : Clear L N H x) (hd : N ∣ M) : Clear L M H x := by
  obtain ⟨v,he,hi,hv⟩ := h
  obtain ⟨q,rfl⟩ := hd
  refine ⟨v,he,?_,hv⟩
  rw [Nat.cast_mul, mul_comm (N : L), mul_assoc]
  exact (integral_nat q).mul hi

theorem of_le (h : Clear L N H x) (hi : L ≤ J) : Clear J N H x := by
  obtain ⟨v,he,hn,hv⟩ := h
  let φ := (IntermediateField.inclusion hi).toRingHom
  refine ⟨φ v,he,?_,fun σ => hv (σ.comp φ)⟩
  simpa only [map_mul,map_natCast] using map_isIntegral_int φ hn

theorem zero (L : CoeffField) (N H : ℕ) : Clear L N H 0 :=
  ⟨0,rfl,by simpa using integral_nat (L := L) 0,fun _ => by simp⟩

theorem one (L : CoeffField) : Clear L 1 0 1 :=
  ⟨1,rfl,by simpa using integral_nat (L := L) 1,fun _ => by simp⟩

theorem natCast (L : CoeffField) (n : ℕ) : Clear L 1 n n := by
  refine ⟨n,rfl,by simpa using integral_nat (L := L) n,fun σ => ?_⟩
  rw [map_natCast, Complex.norm_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

theorem mul (h : Clear L N H x) (h' : Clear L M D y) : Clear L (N*M) (H+D) (x*y) := by
  obtain ⟨a,rfl,ha,ha'⟩ := h
  obtain ⟨b,rfl,hb,hb'⟩ := h'
  refine ⟨a*b,rfl,?_,fun σ => ?_⟩
  · rw [Nat.cast_mul,mul_mul_mul_comm]
    exact ha.mul hb
  rw [map_mul,norm_mul,pow_add]
  exact mul_le_mul (ha' σ) (hb' σ) (norm_nonneg _) (by positivity)

theorem add (h : Clear L N H x) (h' : Clear L N H y) : Clear L N (H+1) (x+y) := by
  obtain ⟨a,rfl,ha,ha'⟩ := h
  obtain ⟨b,rfl,hb,hb'⟩ := h'
  refine ⟨a+b,rfl,?_,fun σ => ?_⟩
  · rw [mul_add]
    exact ha.add hb
  rw [map_add, pow_succ, mul_two]
  exact (norm_add_le _ _).trans (add_le_add (ha' σ) (hb' σ))

theorem pow (h : Clear L N H x) (q : ℕ) : Clear L (N^q) (H*q) (x^q) := by
  induction q with
  | zero => simpa using one L
  | succ q ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

theorem sum {I : Type} (s : Finset I) {v : I → ℂ} (h : ∀ i ∈ s, Clear L N H (v i)) :
    Clear L N (H+s.card) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero L N H
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
    exact ((h i (Finset.mem_insert_self ..)).mono (Nat.le_add_right ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_pow {I : Type} (s : Finset I) (q : I → ℕ) {v : I → ℂ}
    (h : ∀ i ∈ s, Clear L N H (v i)) :
    Clear L (N^(∑ i ∈ s, q i)) (H*(∑ i ∈ s, q i)) (∏ i ∈ s, v i ^ q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one L
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, mul_add]
    exact ((h i (Finset.mem_insert_self ..)).pow (q i)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem lower [NumberField L] (h : Clear L N H x) (hne : x ≠ 0)
    (hN : 0 < N) (hn : N ≤ 2^D) {r : ℕ} (hr : Module.finrank ℚ L ≤ r) :
    (2 : ℝ)⁻¹ ^ (r + (D+H)*r + 1) ≤ ‖x‖ := by
  obtain ⟨v,rfl,hi,hv⟩ := h
  have hn' : (N : ℝ) ≤ 2^D := by exact_mod_cast hn
  apply HeightBox.scalar_lower _ hne
  refine HeightBox.mem_scalars_of_numberField hN hi hr
    (hn'.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))) ?_ (algebraMap L ℂ)
  intro σ
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,pow_add]
  exact mul_le_mul hn' (hv σ) (norm_nonneg _) (by positivity)

end Clear
end ZilberPink.Separation
