import ZilberPink.ABQRealize
import ZilberPink.ACNMark

/-!
# Recovering principal level four from dyadic closure

Congruence modulo four is locally constant in the
dyadic topology. No corresponding inference modulo
three is used here.
-/

namespace ZilberPink.PrincipalLevel

open Set DyadicOrbit.MatrixRows
noncomputable section

variable {r : ℕ} {Γ : Type} [Group Γ] (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2])

abbrev modFour : Γ →* Matrix (Fin r) (Fin r) (ZMod 4) :=
  (PadicInt.toZModPow 2).mapMatrix.toMonoidHom.comp τ

def levelFour : Subgroup Γ := (modFour τ).toHomUnits.ker

theorem mem_levelFour (g : Γ) : g ∈ levelFour τ ↔ (τ g).map (PadicInt.toZModPow 2) = 1 :=
  ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩

theorem index_levelFour : 0 < (levelFour τ).index ∧ (levelFour τ).index ≤ 4^(r*r) := by
  rw [levelFour,Subgroup.index_ker]
  let f : (modFour τ).toHomUnits.range → (Fin r → Fin r → ZMod 4) := fun g => g.val.val
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Units.ext h)
  letI := Finite.of_injective f hi
  refine ⟨Nat.card_pos,(Nat.card_le_card_of_injective f hi).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]

theorem closure_levelFour {S : Set (Matrix (Fin r) (Fin r) ℤ)} {A : Matrix (Fin r) (Fin r) ℤ_[2]}
    (h : A ∈ closure (cast ℤ_[2] '' S)) (ha : A.map (PadicInt.toZModPow 2) = 1) :
    A ∈ closure (cast ℤ_[2] '' {B ∈ S | AtLevel 4 B}) := by
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨_,⟨hu,hd⟩,B,hB,rfl⟩ := mem_closure_iff_nhds.mp h _ (Filter.inter_mem hU (near_digits 2 A))
  refine ⟨_,hu,B,⟨hB,?_⟩,rfl⟩
  have he : (cast ℤ_[2] B).map (PadicInt.toZModPow 2) = cast (ZMod 4) B :=
    Matrix.ext fun i j => map_intCast (PadicInt.toZModPow (p := 2) 2) (B i j)
  exact he.symm.trans (hd.trans ha)

end
end ZilberPink.PrincipalLevel

namespace ZilberPink.Coordinates.Variation.GenericMark

open PrincipalLevel Tensor Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {Z : Subvariety X} (s : V.GenericMark z Z)
    {Γ : Type} [Group Γ] {τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]} {Δ : Subgroup Γ} {d : ℕ}

def loopMatrices (L : Set (RationalChange r)) : Set (Matrix (Fin r) (Fin r) ℤ) :=
  {A | ∃ e ∈ L, cast ℂ A = s.e.act e.l}

theorem inLoopClosure_of_levelFour {L : Set (RationalChange r)}
    (hg : ∀ g ∈ Δ, τ g ∈ closure (cast ℤ_[2] '' s.loopMatrices L))
    (hl : Δ ≤ levelFour τ) : s.InLoopClosure L 4 τ Δ := by
  intro g he
  have h := closure_levelFour (hg g he) ((mem_levelFour τ g).mp (hl he))
  have hm : {A ∈ s.loopMatrices L | AtLevel 4 A} = s.principalMatrices L 4 := by
    ext A
    exact and_comm
  rwa [hm] at h

end
end ZilberPink.Coordinates.Variation.GenericMark
