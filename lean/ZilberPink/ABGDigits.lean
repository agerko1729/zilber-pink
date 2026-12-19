import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Reduction of a dyadic lattice in basis coordinates

The lengths of the retained bands may differ between
coordinates. Their sum computes the logarithm of the index.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section
local notation "R" => ℤ_[2]

theorem digit_eq_zero (j : ℕ) (x : R) : PadicInt.toZModPow j x = 0 ↔ (2 : R)^j ∣ x := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  rfl

theorem digit_eq (j : ℕ) (x y : R) :
    PadicInt.toZModPow j x = PadicInt.toZModPow j y ↔ (2 : R)^j ∣ x - y := by
  rw [← digit_eq_zero,map_sub,sub_eq_zero]

theorem digit_dvd (x : R) (hx : x ≠ 0) (y : R) : (2 : R)^x.valuation ∣ y ↔ x ∣ y := by
  nth_rewrite 2 [PadicInt.unitCoeff_spec hx]
  exact ((PadicInt.unitCoeff hx).isUnit.mul_left_dvd).symm

variable {E ι : Type} [AddCommGroup E] [Module R E] (B : E ≃ₗ[R] (ι → R)) (m : ι → ℕ)

def reduce : E →+ ((i : ι) → ZMod (2^(m i))) where
  toFun x i := PadicInt.toZModPow (m i) (B x i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem reduce_surjective : Function.Surjective (reduce B m) := by
  intro x
  choose y hy using fun i => ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) (m i)) (x i)
  exact ⟨B.symm y,funext fun i => by change PadicInt.toZModPow _ (B (B.symm y) i) = _; rw [B.apply_symm_apply,hy]⟩

theorem reduce_ker (x : E) : x ∈ (reduce B m).ker ↔ ∀ i, (2 : R)^(m i) ∣ B x i := by
  change reduce B m x = 0 ↔ _
  exact ⟨fun h i => (digit_eq_zero _ _).mp (congrFun h i),fun h => funext fun i => (digit_eq_zero _ _).mpr (h i)⟩

theorem reduce_index [Fintype ι] : (reduce B m).ker.index = 2^(∑ i, m i) := by
  classical
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (reduce_surjective B m),AddSubgroup.card_top,
    Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [ZMod.card,Finset.prod_pow_eq_pow_sum]

def multiples (E : Type) [AddCommGroup E] [Module R E] (j : ℕ) : Submodule R E :=
  ((2 : R)^j • LinearMap.id : E →ₗ[R] E).range

theorem ker_uniform (j : ℕ) : (reduce B (fun _ => j)).ker = (multiples E j).toAddSubgroup := by
  ext x
  rw [reduce_ker]
  change (∀ i, (2 : R)^j ∣ B x i) ↔ ∃ v, (2 : R)^j • v = x
  constructor
  · intro h
    choose c hc using h
    refine ⟨B.symm c,B.injective ?_⟩
    rw [map_smul,B.apply_symm_apply]
    exact funext fun i => (hc i).symm
  · rintro ⟨v,rfl⟩ i
    exact ⟨B v i,congrFun (B.map_smul _ _) i⟩

theorem reduce_eq_iff (j : ℕ) (x y : E) :
    reduce B (fun _ => j) x = reduce B (fun _ => j) y ↔ x-y ∈ multiples E j := by
  change _ ↔ x-y ∈ (multiples E j).toAddSubgroup
  rw [← ker_uniform B,AddMonoidHom.mem_ker,map_sub,sub_eq_zero]

include B in
theorem multiples_index [Fintype ι] (j : ℕ) : (multiples E j).toAddSubgroup.index = 2^(j * Fintype.card ι) := by
  rw [← ker_uniform B,reduce_index,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem multiples_antitone : Antitone (multiples E) := by
  rintro j m h _ ⟨v,rfl⟩
  obtain ⟨a,ha⟩ := pow_dvd_pow (2 : R) h
  exact ⟨a • v,by change (2 : R)^j • a • v = (2 : R)^m • v; rw [ha,mul_smul]⟩

theorem map_multiples {W : Type} [AddCommGroup W] [Module R W] (f : E →ₗ[R] W)
    {j : ℕ} {x : E} (h : x ∈ multiples E j) : f x ∈ multiples W j := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨f v,(f.map_smul _ v).symm⟩

end
end ZilberPink.DyadicOrbit
