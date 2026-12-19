import ZilberPink.LocalPacketSpan
import ZilberPink.HeightEmbedding
import ZilberPink.HeightDenominator

/-!
# Small algebraic generators give a small rational basis

Each strict growth step of the rational span uses
up one dimension. It suffices to take products
up to the degree of the field.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

variable {E : Type} [Field E] [NumberField E] {A : ℝ}
open Module

private def space (E : Type) [Field E] [NumberField E] (A : ℝ) (i : ℕ) :=
  Submodule.span ℚ (smallElements E (A^i))

private def multipliers (V : Submodule ℚ E) : Subalgebra ℚ E where
  carrier := {x | ∀ y ∈ V, x*y ∈ V}
  add_mem' ha hb := fun y hy => by rw [add_mul]; exact V.add_mem (ha y hy) (hb y hy)
  mul_mem' ha hb := fun y hy => by rw [mul_assoc]; exact ha _ (hb y hy)
  algebraMap_mem' x := fun y hy => by rw [← Algebra.smul_def]; exact V.smul_mem x hy

variable (hA : 1 ≤ A) (h : Algebra.adjoin ℚ (smallElements E A) = ⊤)
include hA

private theorem space_mono : Monotone (space E A) := by
  intro i j hij
  apply Submodule.span_mono
  rintro x ⟨a,ha,hb⟩
  exact ⟨a,ha,fun σ => (hb σ).trans (pow_le_pow_right₀ hA hij)⟩

include h

private theorem space_stable {i : ℕ} (he : space E A (i+1) ≤ space E A i) : space E A i = ⊤ := by
  let V := space E A i
  have h₁ : 1 ∈ V := Submodule.subset_span ⟨1,map_one _,by intro σ; rw [map_one,norm_one]; exact one_le_pow₀ hA⟩
  have ha : Algebra.adjoin ℚ (smallElements E A) ≤ multipliers V := by
    apply Algebra.adjoin_le
    rintro x ⟨a,ha,hx⟩
    change ∀ y ∈ V, x*y ∈ V
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,hb,hy⟩ := hy
      refine he (Submodule.subset_span ⟨a*b,by rw [map_mul,ha,hb],?_⟩)
      intro σ
      rw [map_mul,norm_mul,pow_succ']
      exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (zero_le_one.trans hA)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact V.add_mem ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact V.smul_mem a hb
  rw [h] at ha
  refine top_unique fun x _ => ?_
  have hx : x ∈ multipliers V := ha (by simp)
  simpa only [mul_one] using hx 1 h₁

theorem integralSpan_of_generators : IntegralSpan E (A^finrank ℚ E) := by
  change space E A (finrank ℚ E) = ⊤
  by_contra hn
  have hv {i : ℕ} (hi : i ≤ finrank ℚ E) : space E A i ≠ ⊤ :=
    fun he => hn (top_unique (he ▸ space_mono hA hi))
  have hh (i : ℕ) (hi : i ≤ finrank ℚ E) : i ≤ finrank ℚ (space E A i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hj : i ≤ finrank ℚ E := by omega
      have he : space E A i < space E A (i+1) := lt_of_le_of_ne (space_mono hA (Nat.le_succ i))
        (fun he => hv hj (space_stable hA h he.ge))
      exact (ih hj).trans_lt (Submodule.finrank_lt_finrank_of_lt he)
  exact hn (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (hh _ le_rfl)))

omit h hA

def Generated (E : Type) [Field E] [NumberField E] (H : ℝ) : Prop :=
  Algebra.adjoin ℚ {x : E | Height.mulHeight₁ x ≤ Real.exp H} = ⊤

theorem Generated.integralSpan {H : ℝ} (h : Generated E H) (hH : 0 ≤ H) :
    IntegralSpan E (Real.exp (finrank ℚ E*(2*H))) := by
  rw [Real.exp_nat_mul]
  apply integralSpan_of_generators (Real.one_le_exp_iff.mpr (by linarith))
  let S := Algebra.adjoin ℚ (smallElements E (Real.exp (2*H)))
  change S = ⊤
  apply top_unique
  rw [← h]
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨n,hn,h₁,h₂⟩ := ProjectiveHeight.exists_denominator x
  have hc : (n:E)*x ∈ S := by
    apply Algebra.subset_adjoin
    refine ⟨⟨_,h₂⟩,rfl,fun σ => ?_⟩
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,two_mul,Real.exp_add]
    exact mul_le_mul (h₁.trans hx) ((HeightBox.norm_embedding_le_mulHeight₁ σ x).trans hx)
      (norm_nonneg _) (Real.exp_pos _).le
  have hh := S.smul_mem hc (n:ℚ)⁻¹
  simpa [Algebra.smul_def,hn.ne'] using hh

end
end ZilberPink.Precision.LineApprox.LocalPacket
