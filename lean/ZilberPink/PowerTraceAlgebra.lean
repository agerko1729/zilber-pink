import ZilberPink.PowerTraceTest
import ZilberPink.TannakianOrbit

/-!
# Powers turn coefficient identities on a subgroup into identities on the whole group
-/

namespace ZilberPink.Tannakian

open Set Arithmetic
noncomputable section

variable {G K I : Type} [Group G] [Field K] {r : I → ℕ} {s : ℕ}

def joint (ρ : ∀ i, G →* Square K (r i)) : Subalgebra K (G → K) :=
  Algebra.adjoin K (range fun j : Σ i, Index (r i) => entry (ρ j.1) j.2)

theorem coefficients_le_joint (ρ : ∀ i, G →* Square K (r i)) (i : I) :
    coefficients (ρ i) ≤ joint ρ := by
  apply Algebra.adjoin_le
  rintro _ ⟨k,rfl⟩
  exact Algebra.subset_adjoin (mem_range_self (⟨i,k⟩ : Σ j, Index (r j)))

theorem entry_pow_mem (σ : G →* Square K s) (i : Index s) (m : ℕ) :
    (fun g => entry σ i (g^m)) ∈ coefficients σ := by
  let Q := coefficients σ
  let X := fun g => σ (if i.1 then g else g⁻¹)
  have hX (a b : Fin s) : (fun g => X g a b) ∈ Q := entry_mem σ (i.1,a,b)
  have he : (fun g => entry σ i (g^m)) = (fun g => (X g ^ m) i.2.1 i.2.2) := by
    funext g
    dsimp only [entry,X]
    split <;> simp only [← inv_pow,map_pow]
  rw [he]
  suffices ∀ (n : ℕ) (a b : Fin s), (fun g => (X g ^ n) a b) ∈ Q from this m _ _
  intro n
  induction n with
  | zero =>
    intro a b
    simp only [pow_zero]
    exact Q.algebraMap_mem _
  | succ n ih =>
    intro a b
    rw [show (fun g => (X g ^ (n+1)) a b) = ∑ j, (fun g => (X g ^ n) a j) * (fun g => X g j b) from
      funext fun g => by simp only [pow_succ,Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply]]
    exact Q.sum_mem fun j _ => Q.mul_mem (ih a j) (hX j b)

theorem powerTrace_mem_of_restriction (ρ : ∀ i, G →* Square K (r i)) (τ : G →* Square K s)
    (H : Subgroup G) {m : ℕ} (hm : ∀ g : G, g^m ∈ H)
    (h : matrixTrace (τ.comp H.subtype) ∈ joint (fun i => (ρ i).comp H.subtype)) :
    powerTrace m τ ∈ joint ρ := by
  let u := fun g : G => (⟨g^m,hm g⟩ : H)
  have he (f : H → K) (hf : f ∈ joint (fun i => (ρ i).comp H.subtype)) : f ∘ u ∈ joint ρ := by
    unfold joint at hf
    induction hf using Algebra.adjoin_induction with
    | mem _ hj =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hj
      change entry ((ρ i).comp H.subtype) j ∘ u ∈ joint ρ
      rw [entry_comp]
      exact coefficients_le_joint ρ i (entry_pow_mem _ j m)
    | algebraMap c => exact (joint ρ).algebraMap_mem c
    | add _ _ _ _ h₁ h₂ => exact (joint ρ).add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact (joint ρ).mul_mem h₁ h₂
  exact he _ h

end
end ZilberPink.Tannakian
