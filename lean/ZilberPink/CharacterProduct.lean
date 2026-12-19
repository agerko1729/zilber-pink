import ZilberPink.CharacterProjected

/-!
# The total degree is the initial degree times the orbit size
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover
namespace Family

variable {B K : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q : ℕ} (D : Family B q) (b : (D.sheets K).Total)

def labelFiber (x : B) :
    (D.sheets K).reached b x ≃ (Sheets.Total.proj : (D.system b).Total → B) ⁻¹' {x} :=
  Equiv.ofBijective (fun t => ⟨⟨x,t⟩,rfl⟩) ⟨by
    intro s t he
    exact eq_of_heq (Sheets.Total.mk.inj (congrArg Subtype.val he)).2,by
    rintro ⟨⟨y,a⟩,hy⟩
    change y = x at hy
    subst y
    exact ⟨a,rfl⟩⟩

def along {x y : B} (γ : Path x y) : (D.sheets K).reached b x ≃ (D.sheets K).reached b y :=
  let H := (D.system b).covering
  let v := Path.Homotopic.Quotient.mk γ
  (D.labelFiber b x).trans ((Equiv.ofBijective (H.monodromy v) (H.monodromy_bijective v)).trans (D.labelFiber b y).symm)

variable [PathConnectedSpace B] (π : B → punctured P)

def productFiber : D.fiber b π ≃ (π ⁻¹' {π b.proj}) × (D.sheets K).reached b b.proj :=
  let e := fun x => D.along b (PathConnectedSpace.somePath x b.proj)
  { toFun := fun u => (⟨u.1.proj,u.2⟩,e _ u.1.label)
    invFun := fun p => ⟨⟨p.1.val,(e _).symm p.2⟩,p.1.2⟩
    left_inv := fun ⟨⟨x,t⟩,_⟩ => Subtype.ext (congrArg (Sheets.Total.mk x) ((e x).symm_apply_apply t))
    right_inv := fun ⟨x,t⟩ => Prod.ext rfl ((e x.val).apply_symm_apply t) }

theorem degree_product :
    (D.fiber b π).ncard = (π ⁻¹' {π b.proj}).ncard * ((D.sheets K).reached b b.proj).ncard := by
  simpa only [Nat.card_prod,Nat.card_coe_set_eq] using Nat.card_congr (D.productFiber b π)

end Family

end
end ZilberPink.Energy.Characters
