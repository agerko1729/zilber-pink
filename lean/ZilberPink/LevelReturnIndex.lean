import ZilberPink.YAProfinite
import ZilberPink.GaloisPacketField

/-!
# Finite-level stabilizers of completed representations
-/

namespace ZilberPink.LevelReturn

open Set Function Filter Trace RiemannCover
open scoped Topology
noncomputable section

variable {W Γ H : Type} [Group W] [Group Γ] [Group H]
    (α : Γ →* MulAut (Completion W)) (ρ : Completion W →* H)

/-- This subgroup fixes the entire representation, including its marking. -/
def fixed : Subgroup Γ where
  carrier := {g | ∀ a, ρ (α g a) = ρ a}
  one_mem' := by intro a; rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh a
    rw [map_mul]
    exact (hg (α h a)).trans (hh a)
  inv_mem' := by
    intro g hg a
    have h := hg (α g⁻¹ a)
    rw [map_inv] at h ⊢
    exact h.symm.trans (congrArg ρ ((α g).apply_symm_apply a))

def values (S : Set W) (g : Γ) (a : S) : ρ.range := ρ.rangeRestrict (α g⁻¹ (eta W a))

variable [TopologicalSpace H] [DiscreteTopology H] (hc : Continuous ρ)
    (ha : ∀ g, Continuous (α g)) {S : Set W} (hs : Submonoid.closure S = ⊤)

include hc ha hs

theorem of_values {g h : Γ} (he : values α ρ S g = values α ρ S h) : g⁻¹*h ∈ fixed α ρ := by
  have hu : ρ ∘ α g⁻¹ = ρ ∘ α h⁻¹ := by
    apply (dense_eta W).equalizer (hc.comp (ha _)) (hc.comp (ha _))
    funext a
    change ρ (α g⁻¹ (eta W a)) = ρ (α h⁻¹ (eta W a))
    have ht : a ∈ Submonoid.closure S := by rw [hs]; trivial
    induction ht using Submonoid.closure_induction with
    | mem a ht => exact congrArg Subtype.val (congrFun he ⟨a,ht⟩)
    | one => simp
    | mul a b _ _ h₁ h₂ => simp only [map_mul,h₁,h₂]
  intro a
  rw [map_mul]
  exact (congrFun hu (α h a)).trans (by rw [map_inv]; exact congrArg ρ ((α h).symm_apply_apply a))

theorem fixed_index [Finite ρ.range] (hS : S.Finite) :
    (fixed α ρ).index ≤ Nat.card ρ.range ^ S.ncard := by
  haveI := hS.to_subtype
  let f := fun a : Γ ⧸ fixed α ρ => values α ρ S a.out
  have hi : Injective f := fun a b he => (Quotient.out_eq a).symm.trans
    ((QuotientGroup.eq.mpr (of_values α ρ hc ha hs he)).trans (Quotient.out_eq b))
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun] at h
  exact h

theorem isOpen_fixed [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hα : ∀ a : W, Continuous (fun g => α g (eta W a))) (hS : S.Finite) : IsOpen (fixed α ρ : Set Γ) := by
  haveI := hS.to_subtype
  have h : Continuous (values α ρ S) := continuous_pi fun i => ((hc.comp ((hα i).comp continuous_inv)).subtype_mk _)
  have he : (fixed α ρ : Set Γ) = values α ρ S ⁻¹' {values α ρ S 1} := by
    ext g
    change g ∈ fixed α ρ ↔ values α ρ S g = values α ρ S 1
    constructor
    · intro hg
      funext i
      apply Subtype.ext
      change ρ (α g⁻¹ (eta W i)) = ρ (α 1⁻¹ (eta W i))
      rw [inv_one,map_one]
      exact (fixed α ρ).inv_mem hg _
    intro h
    simpa only [inv_one,one_mul] using of_values α ρ hc ha hs h.symm
  rw [he]
  exact (isOpen_discrete _).preimage h

end
end ZilberPink.LevelReturn
