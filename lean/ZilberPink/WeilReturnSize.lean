import ZilberPink.WeilResidueTests

/-!
# Counting reduced translates with small trace representatives

An independent integer in the closed interval of radius H is
allowed at each short word. The size of the comparison set
is bounded independently of the modulus.
-/

namespace ZilberPink.Trace.ShortWords

open Function Set
noncomputable section

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) ℤ)
    (α : Γ →* MulAut (Completion G)) (hc : ∀ g, Continuous (α g)) {S : Set G}
    (hg : Submonoid.closure S = ⊤) (hS : S.Finite)

def smallValues (S : Set G) (m H : ℕ) : Set (Completion G → ZMod (2^m)) :=
  {χ ∈ reducedConjugates ρ α m | ∀ a ∈ Energy.tests S (2*r^2),
    ∃ t : ℤ, |t| ≤ (H:ℤ) ∧ χ (eta G a) = (t : ZMod (2^m))}

def possibilities (S : Set G) (r H : ℕ) : ℕ := (2*H+1)^(Energy.tests S (2*r^2)).ncard

include hc hg hS in
theorem smallValues_bound (m H : ℕ) :
    (smallValues ρ α S m H).ncard ≤ possibilities S r H := by
  classical
  let W := Energy.tests S (2*r^2)
  letI := (Energy.finite_tests hS (2*r^2)).fintype
  let M := smallValues ρ α S m H
  have hp (χ : M) (a : W) : ∃ k : Fin (2*H+1),
      readWords S r m χ.val a = (((k.val:ℤ) - (H:ℤ) : ℤ) : ZMod (2^m)) := by
    obtain ⟨t,ht,he⟩ := χ.property.2 a.val a.property
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    let k : Fin (2*H+1) := ⟨(t+H).toNat,by omega⟩
    have hk : (k.val:ℤ) - H = t := by change ((t+H).toNat:ℤ)-H = t; omega
    exact ⟨k,by rw [hk]; exact he⟩
  choose f hf using hp
  have hi : Injective f := by
    intro x y h
    apply Subtype.ext
    refine readWords_injOn ρ α hc hg m x.property.1 y.property.1 ?_
    funext a
    rw [hf,hf,h]
  refine (Nat.card_le_card_of_injective f hi).trans_eq ?_
  change Nat.card (W → Fin (2*H+1)) = (2*H+1)^Nat.card W
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

include hS in
theorem identity_small : ∃ H, ∀ m, reduction m (dyadicCharacter ρ) ∈ smallValues ρ α S m H := by
  obtain ⟨H,hH⟩ := ((Energy.finite_tests hS (2*r^2)).image (fun a => (ρ a).trace.natAbs)).bddAbove
  refine ⟨H,fun m => ⟨?_,fun a ha => ⟨(ρ a).trace,?_,?_⟩⟩⟩
  · exact ⟨_,⟨1,by change dyadicCharacter ρ ∘ α (1:Γ)⁻¹ = _; rw [inv_one,map_one]; rfl⟩,rfl⟩
  · have hh := hH (mem_image_of_mem _ ha)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh
  simp only [reduction,comp_apply,dyadicCharacter_eta,map_intCast]

end
end ZilberPink.Trace.ShortWords
