import ZilberPink.ScottIrreducible
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Changing the field in the rigidity criterion
-/

namespace ZilberPink.Scott

open Set Function Module
noncomputable section

variable {K L G : Type} [Field K] [Field L] [Group G] {r : ℕ}

theorem irreducible_of_extension (f : K →+* L) {ρ : G →* Mat K r} {τ : G →* Mat L r}
    (ht : ∀ g, (ρ g).map f = τ g) (hτ : Irreducible τ) : Irreducible ρ := by
  classical
  intro U hU
  let b := finBasis K U
  let B := fun i => f ∘ (b i).val
  let W := Submodule.span L (range B)
  have he (x : U) : f ∘ x.val ∈ W := by
    have hx : x ∈ Submodule.span K (range b) := by rw [b.span_eq]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact Submodule.subset_span (mem_range_self i)
    | zero =>
      rw [show f ∘ (0:U).val = 0 from funext fun _ => map_zero f]
      exact W.zero_mem
    | add x y _ _ hx hy =>
      rw [show f ∘ (x+y).val = f ∘ x.val + f ∘ y.val from funext fun _ => map_add f _ _]
      exact W.add_mem hx hy
    | smul a x _ hx =>
      rw [show f ∘ (a • x).val = f a • (f ∘ x.val) from funext fun _ => map_mul f _ _]
      exact W.smul_mem _ hx
  have hw (g : G) : W ≤ W.comap (τ g).mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have h := he ⟨(ρ g).mulVec (b i).val,hU g _ (b i).property⟩
    change (τ g).mulVec (f ∘ (b i).val) ∈ W
    rw [← ht,← show f ∘ (ρ g).mulVec (b i).val = _ from funext fun j => f.map_mulVec _ _ j]
    exact h
  rcases hτ W (fun g _ hx => hw g hx) with h | h
  · left
    apply bot_unique
    intro x hx
    have hz : f ∘ x = 0 := show f ∘ x ∈ (⊥ : Submodule L _) from h ▸ he ⟨x,hx⟩
    exact funext fun i => f.injective ((congrFun hz i).trans (map_zero f).symm)
  right
  apply Submodule.eq_of_le_of_finrank_le le_top
  have hr := finrank_range_le_card (R := L) B
  change finrank L W ≤ _ at hr
  rw [h] at hr
  simpa using hr

private def flat (K : Type) [Field K] (r : ℕ) : Mat K r ≃ₗ[K] (Fin r × Fin r → K) where
  toFun A ij := A ij.1 ij.2
  invFun w i j := w (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_le_field (f : K →+* L) (U : Submodule K (Mat K r)) (W : Submodule L (Mat L r))
    (he : ∀ X : U, X.val.map f ∈ W) : finrank K U ≤ finrank L W := by
  letI : Algebra K L := f.toAlgebra
  let b := finBasis K U
  let c : Fin (finrank K U) → W := fun i => ⟨(b i).val.map f,he (b i)⟩
  have h₁ : LinearIndependent K (fun i => flat K r (b i).val) :=
    b.linearIndependent.map' ((flat K r).toLinearMap.comp U.subtype)
      (LinearMap.ker_eq_bot.mpr ((flat K r).injective.comp Subtype.val_injective))
  have h₂ := (linearIndependent_algebraMap_comp_iff (S := L)).mpr h₁
  have h₃ : LinearIndependent L c := LinearIndependent.of_comp ((flat L r).toLinearMap.comp W.subtype) h₂
  simpa only [Fintype.card_fin] using h₃.fintype_card_le_finrank

theorem codim_eq_map (f : K →+* L) (A : Mat K r) : codim A = codim (A.map f) := by
  let U := commutator A A
  let W := commutator (A.map f) (A.map f)
  have he (X : Mat K r) : W (X.map f) = (U X).map f := by
    change A.map f * X.map f - X.map f * A.map f = f.mapMatrix (A*X-X*A)
    rw [map_sub,map_mul,map_mul]
    rfl
  have hr : finrank K U.range ≤ finrank L W.range := by
    refine finrank_le_field f _ _ fun X => ?_
    obtain ⟨Y,hY⟩ := X.property
    exact ⟨Y.map f,by rw [he,hY]⟩
  have hk : finrank K U.ker ≤ finrank L W.ker := by
    refine finrank_le_field f _ _ fun X => ?_
    change W (X.val.map f) = 0
    rw [he,show U X.val = 0 from X.property]
    exact map_zero f.mapMatrix
  have h₁ := U.finrank_range_add_finrank_ker
  have h₂ := W.finrank_range_add_finrank_ker
  have hk' : finrank K (Mat K r) = r*r := by simp [Mat,finrank_matrix]
  have hl' : finrank L (Mat L r) = r*r := by simp [Mat,finrank_matrix]
  rw [hk'] at h₁
  rw [hl'] at h₂
  change finrank K U.range = finrank L W.range
  omega

end
end ZilberPink.Scott
