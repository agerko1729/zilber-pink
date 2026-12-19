import ZilberPink.WeilReturnGrowth
import ZilberPink.WeilReturnSize

/-!
# A quantitative arithmetic return test

If the trace orbit is infinite then the fraction of its
reductions represented by small integers on every short
word is bounded by A times the number of possible lists
divided by the modulus, for one constant A at all depths.
-/

namespace ZilberPink.Trace.ShortWords

open Function Set Arithmetic

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) ℤ)
    (α : Γ →* MulAut (Completion G)) (hc : ∀ g, Continuous (α g)) {S : Set G}
    (hg : Submonoid.closure S = ⊤) (hS : S.Finite)
    (hρ : (matrixRep (castRep ρ ℂ)).IsSemisimpleRepresentation)

def SmallReturns (S : Set G) : Prop :=
  ∀ A : ℕ, ∃ m H : ℕ, A*(reducedConjugates ρ α m).ncard*possibilities S r H <
    2^m*(smallValues ρ α S m H).ncard

include hc hg hS hρ in
theorem smallValues_scarce (h : ¬ (traceOrbit α (matrixTrace (dyadic ρ))).Finite) :
    ∃ A : ℕ, ∀ m H : ℕ, 2^m*(smallValues ρ α S m H).ncard ≤
      A*(reducedConjugates ρ α m).ncard*possibilities S r H := by
  obtain ⟨A,hA⟩ := infinite_orbit_growth ρ α hc hg hS hρ h
  exact ⟨A,fun m H => Nat.mul_le_mul (hA m) (smallValues_bound ρ α hc hg hS m H)⟩

include hS in
theorem smallReturns_of_finite (h : (traceOrbit α (matrixTrace (dyadic ρ))).Finite) :
    SmallReturns ρ α S := by
  have hf : (conjugates ρ α).Finite := (finite_matrixOrbit_iff ρ α).mp h
  obtain ⟨H,hH⟩ := identity_small ρ α hS
  intro A
  let m := A*(conjugates ρ α).ncard*possibilities S r H
  have ht : (smallValues ρ α S m H).Finite :=
    (hf.image (reduction m)).subset (fun _ hχ => hχ.1)
  have hp := (ncard_pos ht).mpr ⟨_,hH m⟩
  refine ⟨m,H,lt_of_le_of_lt (show _ ≤ m from ?_) (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hp))⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (ncard_image_le hf))

include hc hg hS hρ in
theorem finite_iff_smallReturns :
    (traceOrbit α (matrixTrace (dyadic ρ))).Finite ↔ SmallReturns ρ α S := by
  refine ⟨smallReturns_of_finite ρ α hS,fun h => ?_⟩
  by_contra hf
  obtain ⟨A,hA⟩ := smallValues_scarce ρ α hc hg hS hρ hf
  obtain ⟨m,H,h⟩ := h A
  exact h.not_ge (hA m H)

end ZilberPink.Trace.ShortWords
