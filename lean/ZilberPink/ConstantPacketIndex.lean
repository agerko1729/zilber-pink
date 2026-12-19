import ZilberPink.KummerFormula
import Mathlib.GroupTheory.Index

/-!
# Fixing an additional field in a finite orbit

Restriction to a subgroup preserves a finite
orbit when its size is relatively prime to
the subgroup index.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Separation

theorem orbit_eq_of_coprime {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) (x : X)
    (h : (MulAction.orbit G x).Finite) (hc : Nat.Coprime (MulAction.orbit G x).ncard H.index) :
    MulAction.orbit H x = MulAction.orbit G x := by
  let U := MulAction.stabilizer G x
  have hh : MulAction.orbit H x ⊆ MulAction.orbit G x := by
    rintro y ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  have he : (MulAction.orbit G x).ncard ∣ (MulAction.orbit H x).ncard * H.index := by
    rw [← MulAction.index_stabilizer,← MulAction.index_stabilizer]
    change U.index ∣ U.relIndex H * H.index
    rw [← Subgroup.inf_relIndex_right,Subgroup.relIndex_mul_index inf_le_right]
    exact Subgroup.index_dvd_of_le inf_le_left
  have hp : 0 < (MulAction.orbit H x).ncard :=
    (Set.ncard_pos (h.subset hh)).mpr ⟨x,MulAction.mem_orbit_self _⟩
  exact Set.eq_of_subset_of_ncard_le hh (Nat.le_of_dvd hp (hc.dvd_of_dvd_mul_right he)) h

def gaussianAut : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | σ Complex.I = Complex.I}
  one_mem' := rfl
  mul_mem' {σ _τ} hσ hτ := (congrArg σ hτ).trans hσ
  inv_mem' {σ} hσ := σ.symm_apply_eq.mpr hσ.symm

instance : MulAction gaussianAut ℂ where
  smul σ x := σ.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def fixedAut (E : CoeffField) : Subgroup gaussianAut where
  carrier := {σ | ∀ z : E, σ.val (z:ℂ) = z}
  one_mem' _ := rfl
  mul_mem' {σ _τ} hσ hτ z := (congrArg σ.val (hτ z)).trans (hσ z)
  inv_mem' {σ} hσ z := σ.val.symm_apply_eq.mpr (hσ z).symm

theorem fixedAut_gaussian : fixedAut Gaussian.field = ⊤ := by
  apply top_unique
  intro σ _ z
  exact DFunLike.congr_fun (fixes_gaussian _ σ.property) z

theorem fixedAut_index (E : CoeffField) [NumberField E] :
    0 < (fixedAut E).index ∧ (fixedAut E).index ≤ Module.finrank ℚ E := by
  let H := fixedAut E
  let f := fun a : gaussianAut ⧸ H => a.out.val.toRingHom.comp (algebraMap E ℂ)
  have hf : Function.Injective f := by
    intro a b he
    rw [← Quotient.out_eq a,← Quotient.out_eq b,QuotientGroup.eq]
    intro z
    change a.out.val.symm (b.out.val (z:ℂ)) = z
    exact a.out.val.symm_apply_eq.mpr (DFunLike.congr_fun he z).symm
  haveI := Finite.of_injective f hf
  change 0 < Nat.card (gaussianAut ⧸ H) ∧ Nat.card (gaussianAut ⧸ H) ≤ _
  refine ⟨Nat.card_pos,(Nat.card_le_card_of_injective f hf).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card,NumberField.Embeddings.card]

end
end ZilberPink.Precision.LineApprox
