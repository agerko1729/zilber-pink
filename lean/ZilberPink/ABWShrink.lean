import ZilberPink.ABWPivot

/-!
# Capturing the same finite annihilator after elimination

The digit cost of a pivot is bounded by the integer
pairing of its column with the cutting row.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

variable {Γ : Type} [Group Γ] (A : Action Γ (Space q)) (m j : ℕ)

def Cuts (B : Fin n → ZVec q) (f : ZVec q) : Prop :=
  (∀ x ∈ A.bandKernel m, test f ((2:R)^j • x) ∈ multiples R m) ∧
    ∃ p, dotProduct f (B p) ≠ 0

variable {m j} {B : Fin (n+1) → ZVec q} {f : ZVec q}

theorem shrink_captures (hd : A.Captures m j (columns B)) (hf : Cuts A m j B f) :
    ∃ (s : ℕ) (C : Fin n → ZVec q), 2^s ≤ height f * size B ∧
      size C ≤ n * (2 * height f * (size B)^2) ∧ A.Captures m (s+j) (columns C) := by
  obtain ⟨hh,p,hp⟩ := hf
  let c := dotProduct f (B p)
  let s := (c:R).valuation
  obtain ⟨hb,a,ha⟩ := digit_loss c hp
  have he : 2^s ≤ height f * size B :=
    hb.trans ((dot_le _ _).trans (Nat.mul_le_mul_left _ (height_le_size B p)))
  let C := shrink B f p
  let M := columns C ⊔ multiples (Space q) m
  let L := eliminate B f p
  have hL : columns B ⊔ multiples (Space q) m ≤ M.comap L :=
    sup_le (fun _ hz => Submodule.mem_sup_left (eliminate_mem _ _ _ hz))
      (fun _ hz => Submodule.mem_sup_right (map_multiples _ hz))
  refine ⟨s,C,he,size_shrink B f p,fun x hx => ?_⟩
  let v := (2:R)^j • x
  have h₁ : L v ∈ M := hL (hd x hx)
  have h₂ : test f v • column (B p) ∈ M := by
    obtain ⟨b,hb⟩ := hh x hx
    apply Submodule.mem_sup_right
    refine ⟨b • column (B p),?_⟩
    change (2:R)^m * b = test f v at hb
    change (2:R)^m • (b • column (B p)) = _
    rw [smul_smul,hb]
  have h₃ : (c:R) • v ∈ M := by
    have h := M.add_mem h₁ h₂
    change (c:R) • v - test f v • column (B p) + test f v • column (B p) ∈ M at h
    rwa [sub_add_cancel] at h
  rw [pow_add,mul_smul,show (2:R)^s = a*(c:R) by rw [mul_comm]; exact ha,mul_smul]
  exact M.smul_mem a h₃

end ShortRows

end
end ZilberPink.DyadicOrbit
