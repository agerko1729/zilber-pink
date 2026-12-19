import ZilberPink.LocalPacketPrime

/-!
# A small congruence representative in every complex embedding

Only a rational spanning family of algebraic
integers is needed. Its integral span need not
be the ring of integers.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

variable (E : Type) [Field E] [NumberField E]

def smallElements (A : ℝ) : Set E :=
  {x | ∃ c : 𝓞 E, algebraMap (𝓞 E) E c = x ∧ ∀ σ : E →+* ℂ, ‖σ x‖ ≤ A}

def IntegralSpan (A : ℝ) : Prop := Submodule.span ℚ (smallElements E A) = ⊤

variable {E} {A : ℝ}

theorem IntegralSpan.exists_basis (h : IntegralSpan E A) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ E)) ℚ E, ∀ i, b i ∈ smallElements E A := by
  classical
  let b := Module.Basis.ofSpan h.ge
  let e := b.indexEquiv (Module.finBasis ℚ E)
  exact ⟨b.reindex e,fun i => Module.Basis.ofSpan_subset h.ge ⟨_,(b.reindex_apply e i).symm⟩⟩

theorem IntegralSpan.round (h : IntegralSpan E A) (x : E) :
    ∃ c : 𝓞 E, ∀ σ : E →+* ℂ, ‖σ (x - algebraMap (𝓞 E) E c)‖ ≤ Module.finrank ℚ E * A := by
  classical
  obtain ⟨b,hb⟩ := h.exists_basis
  choose v hv hB using hb
  let r := b.repr x
  let c := ∑ i, (⌊r i⌋ : ℤ) • v i
  have he : x - algebraMap (𝓞 E) E c = ∑ i, (r i - (⌊r i⌋:ℚ)) • b i := by
    unfold c
    simp only [sub_smul,Finset.sum_sub_distrib,map_sum,map_zsmul,hv]
    rw [b.sum_repr]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [Algebra.smul_def]
  refine ⟨c,fun σ => ?_⟩
  rw [he,map_sum]
  calc
    _ ≤ ∑ i, ‖σ ((r i - (⌊r i⌋:ℚ)) • b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℚ E), A := by
      apply Finset.sum_le_sum
      intro i _
      let q := r i - (⌊r i⌋:ℚ)
      have hq : |q| ≤ 1 := by
        unfold q
        rw [abs_le]
        constructor <;> linarith [Int.floor_le (r i),Int.lt_floor_add_one (r i)]
      change ‖σ.toRatAlgHom (q • b i)‖ ≤ A
      rw [Algebra.smul_def,map_mul,AlgHom.commutes,norm_mul]
      have hq' : ‖algebraMap ℚ ℂ q‖ ≤ 1 := by
        change ‖(q:ℂ)‖ ≤ 1
        rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,← Rat.cast_abs]
        exact_mod_cast hq
      exact (mul_le_of_le_one_left (norm_nonneg _) hq').trans (hB i σ)
    _ = _ := by simp

theorem IntegralSpan.small_generator (h : IntegralSpan E A) {P : Ideal (𝓞 E)} (hP : P.IsPrime)
    {k : ℕ} (hk : k ≠ 0) (hp : (k:𝓞 E) ∈ P) :
    ∃ c ∈ P, c ∉ P^2 ∧ ∀ σ : E →+* ℂ, ‖σ (algebraMap (𝓞 E) E c)‖ ≤ (k:ℝ)^2 * (Module.finrank ℚ E * A) := by
  obtain ⟨a,ha,ha'⟩ := exists_local_generator P hP hk hp
  let φ := algebraMap (𝓞 E) E
  let x := φ a / (k:E)^2
  obtain ⟨b,hb⟩ := h.round x
  let c := a - (k:𝓞 E)^2*b
  have hd : (k:𝓞 E)^2*b ∈ P^2 := (P^2).mul_mem_right _ (Ideal.pow_mem_pow hp _)
  have hd' : (k:𝓞 E)^2*b ∈ P := (Ideal.pow_le_self (by decide : 2 ≠ 0)) hd
  have he : φ c = (k:E)^2*(x-φ b) := by
    unfold c x
    rw [map_sub,map_mul,map_pow,map_natCast,mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hk))]
  refine ⟨c,P.sub_mem ha hd',?_,fun σ => ?_⟩
  · intro hc
    exact ha' (by simpa only [c,sub_add_cancel] using (P^2).add_mem hc hd)
  rw [he,map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hb σ) (sq_nonneg _)

end
end ZilberPink.Precision.LineApprox.LocalPacket
