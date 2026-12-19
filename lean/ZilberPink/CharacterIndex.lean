import ZilberPink.CharacterProduct
import ZilberPink.CharacterStabilizer

/-!
# The geometric stabilizer index and the degree of the reduced cover
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover
namespace Family
variable {B A : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q : ℕ} (D : Family B q) (c : (D.sheets A).Total)

theorem index_eq_card : (D.stabilizer c).index = ((D.sheets A).reached c c.proj).ncard := by
  let f := (Sheets.Total.proj : (D.system c).Total → B)
  let p := (D.system c).covering
  letI := basedFiberAction p c.proj
  let u : f ⁻¹' {c.proj} := ⟨D.start c,rfl⟩
  have he : reachedFiber f u.val = f ⁻¹' {c.proj} := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,D.joined_start c x⟩⟩
  change (MulAction.stabilizer (FundamentalGroup B c.proj) u).index = _
  rw [MulAction.index_stabilizer,orbit_ncard_reachedFiber p u,he]
  simpa only [Nat.card_coe_set_eq] using (Nat.card_congr (D.labelFiber c c.proj)).symm

variable [PathConnectedSpace B] (π : B → punctured P)

theorem degree_index : (D.fiber c π).ncard = (π ⁻¹' {π c.proj}).ncard * (D.stabilizer c).index := by
  rw [D.degree_product,D.index_eq_card]

theorem degree_of_fixed (h : D.stabilizer c = ⊤) :
    (D.fiber c π).ncard = (π ⁻¹' {π c.proj}).ncard := by
  rw [D.degree_index,h,Subgroup.index_top,mul_one]

end Family

end
end ZilberPink.Energy.Characters
