import ZilberPink.ACNGeneric
import ZilberPink.ABLGeometric

/-!
# A uniform index bound for geometric monodromy in the generic group

Since principal level three suffices, the index is at most
the number of all rank-sized matrices modulo three.
-/

namespace ZilberPink.PrincipalLevel

noncomputable section
variable {r : ℕ} {Γ : Type} [Group Γ] (T : Γ →* Matrix (Fin r) (Fin r) ℤ) (n : ℕ)

def integralKernel : Subgroup Γ := ((cast (ZMod n)).toMonoidHom.comp T).toHomUnits.ker

theorem mem_integralKernel (g : Γ) : g ∈ integralKernel T n ↔ AtLevel n (T g) :=
  ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩

theorem index_integralKernel [NeZero n] : 0 < (integralKernel T n).index ∧
    (integralKernel T n).index ≤ n^(r*r) := by
  rw [integralKernel,Subgroup.index_ker]
  let f : ((cast (ZMod n)).toMonoidHom.comp T).toHomUnits.range → (Fin r → Fin r → ZMod n) := fun g => g.val.val
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Units.ext h)
  letI := Finite.of_injective f hi
  refine ⟨Nat.card_pos,(Nat.card_le_card_of_injective f hi).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]

end
end ZilberPink.PrincipalLevel

namespace ZilberPink.Coordinates

noncomputable section

open PrincipalLevel
variable {r : ℕ}

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {Z : Subvariety X} {d : ℕ} {e : RationalChange r}

theorem genericLoops_index_le (hs : M.Smooth) (z : X) :
    (V.genericLoops hs z).relIndex (V.monodromyGroup z) ≤ 3^(r*r) := by
  obtain ⟨T,hT⟩ := V.exists_integral_monodromy_matrices z
  have hl : integralKernel T 3 ≤ (V.genericLoops hs z).subgroupOf (V.monodromyGroup z) := by
    intro g hg
    have hp : g.val.Principal 3 := ⟨_,hT g,(mem_integralKernel _ _ _).mp hg⟩
    have hi : g.val.integral := by
      obtain ⟨γ,hγ⟩ := g.property
      exact hγ ▸ V.transportChange_integral γ
    exact ⟨⟨hi,V.principal_monodromy hs g.property (Or.inl rfl) hp⟩,g.property⟩
  obtain ⟨hpos,hbound⟩ := index_integralKernel T 3
  exact (Nat.le_of_dvd hpos (Subgroup.index_dvd_of_le hl)).trans hbound

end Variation

end

end ZilberPink.Coordinates
