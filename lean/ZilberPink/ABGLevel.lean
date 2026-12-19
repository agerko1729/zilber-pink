import ZilberPink.ABGMark

/-!
# The subgroup fixing a dyadic marking

The level is the kernel of the action on the entire
band. Its index bounds the required number of markings
without making any assumption about arithmetic returns.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action
variable (A : Action Γ E)

theorem bandAct_one (m : ℕ) (x : A.Band m) : A.bandAct m 1 x = x := by
  obtain ⟨x,rfl⟩ := (multiples A.Enlargement m).mkQ_surjective x
  rw [bandAct_mkQ,act_one]

theorem bandAct_mul (m : ℕ) (g h : Γ) (x : A.Band m) :
    A.bandAct m (g*h) x = A.bandAct m g (A.bandAct m h x) := by
  obtain ⟨x,rfl⟩ := (multiples A.Enlargement m).mkQ_surjective x
  simp only [bandAct_mkQ,act_mul]

def bandAction (m : ℕ) : Γ →* (A.Band m ≃ₗ[R] A.Band m) where
  toFun g := { A.bandAct m g with
    invFun := A.bandAct m g⁻¹
    left_inv := fun x => by change A.bandAct m g⁻¹ (A.bandAct m g x) = x; rw [← bandAct_mul,inv_mul_cancel,bandAct_one]
    right_inv := fun x => by change A.bandAct m g (A.bandAct m g⁻¹ x) = x; rw [← bandAct_mul,mul_inv_cancel,bandAct_one] }
  map_one' := LinearEquiv.ext (A.bandAct_one m)
  map_mul' g h := LinearEquiv.ext (A.bandAct_mul m g h)

def level (m : ℕ) : Subgroup Γ := (A.bandAction m).ker

namespace Translates
variable {A} (S : A.Translates)

theorem mark_eq_iff (m : ℕ) (g h : Γ) : S.mark m g = S.mark m h ↔ A.bandAction m g = A.bandAction m h := by
  constructor
  · intro he
    apply LinearEquiv.ext
    intro x
    change A.bandAct m g x = A.bandAct m h x
    rw [S.act_eq_of_mark le_rfl he]
  intro he
  funext i j
  exact congrArg (A.bandTest m (S.g i)) (DFunLike.congr_fun he ((multiples A.Enlargement m).mkQ (S.basis.dualBasis j)))

theorem mem_level (m : ℕ) (g : Γ) : g ∈ A.level m ↔ S.mark m g = S.mark m 1 := by
  rw [mark_eq_iff,map_one]
  rfl

theorem index_level (m : ℕ) : (A.level m).index = Nat.card (Set.range (S.mark m)) := by
  let u := A.bandAction m
  choose g hg using fun t : u.range => t.property
  let f := fun t : u.range => (⟨S.mark m (g t),⟨g t,rfl⟩⟩ : Set.range (S.mark m))
  have hi : Function.Injective f := by
    intro t s h
    have he := (S.mark_eq_iff m _ _).mp (congrArg Subtype.val h)
    exact Subtype.ext ((hg t).symm.trans (he.trans (hg s)))
  have hs : Function.Surjective f := by
    rintro ⟨_,v,rfl⟩
    exact ⟨⟨u v,⟨v,rfl⟩⟩,Subtype.ext ((S.mark_eq_iff m _ v).mpr (hg _))⟩
  exact (Subgroup.index_ker _).trans (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩))

include S in
theorem index_level_le (m : ℕ) : 0 < (A.level m).index ∧ (A.level m).index ≤ 2^(m * (finrank R E)^2) := by
  rw [S.index_level]
  exact ⟨Nat.card_pos,S.mark_card_le m⟩

end Translates
end Action

end
end ZilberPink.DyadicOrbit
