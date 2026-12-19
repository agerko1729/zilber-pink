import ZilberPink.InducedMatrix
import ZilberPink.ATTest

/-!
# Containment along a homomorphism of groups

An embedding after restriction to a finite-index
overgroup gives an embedding into a representation
of the whole group by induction.
-/

namespace ZilberPink.Coordinates

open Arithmetic Function DirectImage
noncomputable section

variable {N G : Type} [Group N] [Group G] (f : N →* G) {r : ℕ} (σ : N →* Square ℂ r)

def BettiInclusion : Prop :=
  ∃ (s : ℕ) (ρ : G →* Square ℂ s) (X : Matrix (Fin s) (Fin r) ℂ),
    Injective X.mulVec ∧ ∀ a, ρ (f a) * X = X * σ a

theorem BettiInclusion.of_finiteIndex {H : Subgroup G} (h : H.FiniteIndex) (hf : f.range ≤ H)
    {s : ℕ} (ρ : H →* Square ℂ s) (X : Matrix (Fin s) (Fin r) ℂ)
    (hi : Injective X.mulVec) (he : ∀ a, ρ ⟨f a,hf ⟨a,rfl⟩⟩ * X = X * σ a) : BettiInclusion f σ := by
  letI := h
  obtain ⟨F⟩ := exists_cosetFrames H
  let T := insertAt (r := s) (K := ℂ) F.ref
  refine ⟨_,F.induce ρ,T*X,?_,fun a => ?_⟩
  · intro x y hxy
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hxy
    exact hi (insertAt_injective F.ref hxy)
  let t : H := ⟨f a,hf ⟨a,rfl⟩⟩
  have h' : F.induce ρ (f a) * T = T * ρ t := F.induce_ref ρ t
  rw [← Matrix.mul_assoc,h',Matrix.mul_assoc,he,Matrix.mul_assoc]

theorem BettiInclusion.of_virtual_retraction {H : Subgroup G} (h : H.FiniteIndex) (hf : f.range ≤ H)
    (π : H →* N) (he : ∀ a, π ⟨f a,hf ⟨a,rfl⟩⟩ = a) : BettiInclusion f σ := by
  refine BettiInclusion.of_finiteIndex f σ h hf (σ.comp π) 1 ?_ (fun a => ?_)
  · intro x y hh
    simpa only [Matrix.one_mulVec] using hh
  simp only [MonoidHom.comp_apply,he,mul_one,one_mul]

theorem BettiInclusion.of_kernel (h : f.range.FiniteIndex) (hk : ∀ n ∈ f.ker, σ n = 1) :
    BettiInclusion f σ := by
  have he (a b : N) (h : f a = f b) : σ a = σ b := by
    have hh : a*b⁻¹ ∈ f.ker := by change f (a*b⁻¹) = 1; rw [map_mul,map_inv,h,mul_inv_cancel]
    calc
      σ a = σ (a*b⁻¹*b) := by rw [inv_mul_cancel_right]
      _ = σ b := by rw [map_mul,hk _ hh,one_mul]
  choose u hu using f.rangeRestrict_surjective
  have h' (g : f.range) : f (u g) = g.val := congrArg Subtype.val (hu g)
  let ρ : f.range →* Square ℂ r :=
    { toFun := fun g => σ (u g)
      map_one' := (he _ 1 (by rw [h',map_one]; rfl)).trans (map_one _)
      map_mul' a b := (he _ (u a*u b) (by rw [map_mul,h',h',h']; rfl)).trans (map_mul _ _ _) }
  refine BettiInclusion.of_finiteIndex f σ h le_rfl ρ 1 ?_ (fun a => ?_)
  · intro x y hh
    simpa only [Matrix.one_mulVec] using hh
  rw [mul_one,one_mul]
  exact he _ _ (h' _)

end
end ZilberPink.Coordinates
