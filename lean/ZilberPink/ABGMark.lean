import ZilberPink.ABGBand

/-!
# The marking modulo a fixed power of two

There are at most as many markings as square matrices
over the residue ring. Agreement of markings implies
agreement of the actions on every shorter band.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

def bandAct (j : ℕ) (g : Γ) : A.Band j →ₗ[R] A.Band j :=
  (multiples A.Enlargement j).mapQ (multiples A.Enlargement j) (A.act g) (fun _ hx => map_multiples _ hx)

theorem bandAct_mkQ (j : ℕ) (g : Γ) (x : A.Enlargement) :
    A.bandAct j g ((multiples A.Enlargement j).mkQ x) = (multiples A.Enlargement j).mkQ (A.act g x) := rfl

theorem bandTest_act (j : ℕ) (g h : Γ) (x : A.Band j) :
    A.bandTest j h (A.bandAct j g x) = A.bandTest j (h*g) x := by
  obtain ⟨x,rfl⟩ := (multiples A.Enlargement j).mkQ_surjective x
  exact A.test_act j g h x

namespace Translates

variable {A} (S : A.Translates)
local notation "q" => finrank R E

def mark (m : ℕ) (g : Γ) : Fin q → Fin q → ZMod (2^m) :=
  fun i j => A.test m (S.g i) (A.act g (S.basis.dualBasis j))

theorem mark_card_le (m : ℕ) : Nat.card (Set.range (S.mark m)) ≤ 2^(m * q^2) := by
  have h := Nat.card_le_card_of_injective (Subtype.val : Set.range (S.mark m) → _) Subtype.val_injective
  rw [show Nat.card (Fin q → Fin q → ZMod (2^m)) = 2^(m * q^2) from ?_] at h
  · exact h
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul,← pow_mul,
    pow_two]

theorem act_eq_of_mark {j m : ℕ} (hj : j ≤ m) {g h : Γ} (he : S.mark m g = S.mark m h) :
    A.bandAct j g = A.bandAct j h := by
  let p := (multiples A.Enlargement j).mkQ
  have hl : p.comp (A.act g) = p.comp (A.act h) := by
    apply S.basis.dualBasis.ext
    intro l
    apply (Submodule.Quotient.eq _).mpr
    apply multiples_antitone hj
    exact (S.separates m _ _).mp fun i => congrFun (congrFun he i) l
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (multiples A.Enlargement j).mkQ_surjective x
  exact DFunLike.congr_fun hl v

/-- If a transport realizes the prescribed translate of
the marking, identity evaluation after transport is the
translated row on the source. -/
theorem transported_test {j m : ℕ} (hj : j ≤ m) {g h : Γ} (he : S.mark m g = S.mark m h) (x : A.Band j) :
    A.bandTest j 1 (A.bandAct j g x) = A.bandTest j h x := by
  rw [S.act_eq_of_mark hj he,bandTest_act,one_mul]

theorem source_test {j m : ℕ} (hj : j ≤ m) {g : Γ} (he : S.mark m g = S.mark m 1) (h : Γ) (x : A.Band j) :
    A.bandTest j h (A.bandAct j g x) = A.bandTest j h x := by
  rw [S.act_eq_of_mark hj he,bandTest_act,mul_one]

end Translates
end Action

end
end ZilberPink.DyadicOrbit
