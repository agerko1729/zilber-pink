import ZilberPink.CharacterProjected

/-!
# The full and reduced stabilizers on the initial parameter cover
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover
namespace Family

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {q : ℕ} (D : Family B q) {K : Type} (c : (D.sheets K).Total)

/-- Based loops on the initial parameter cover which fix the given character. -/
def stabilizer : Subgroup (FundamentalGroup B c.proj) :=
  letI := basedFiberAction (D.system c).covering c.proj
  MulAction.stabilizer _ (⟨D.start c,rfl⟩ : (Sheets.Total.proj : (D.system c).Total → B) ⁻¹' {c.proj})

variable (m : ℕ) (b : (D.sheets ℤ).Total)

theorem homeomorphic (h : Bijective (D.reduce m b)) :
    ∃ e : (D.system b).Total ≃ₜ (D.system (D.reduced m b)).Total, ⇑e = D.reduce m b := by
  have hi := (D.system (D.reduced m b)).covering.isLocalHomeomorph
  have hh : IsLocalHomeomorph (Sheets.Total.proj ∘ D.reduce m b) := (D.system b).covering.isLocalHomeomorph
  have ht := hh.of_comp hi (D.continuous_reduce m b)
  exact ⟨(Equiv.ofBijective _ h).toHomeomorphOfContinuousOpen ht.continuous ht.isOpenMap,rfl⟩

theorem stabilizer_eq (h : Injective (D.reduce m b)) :
    D.stabilizer b = D.stabilizer (D.reduced m b) := by
  ext a
  let H := (D.system b).covering
  let H' := (D.system (D.reduced m b)).covering
  let x : (Sheets.Total.proj : (D.system b).Total → B) ⁻¹' {b.proj} := ⟨D.start b,rfl⟩
  let y : (Sheets.Total.proj : (D.system (D.reduced m b)).Total → B) ⁻¹' {b.proj} := ⟨D.start _,rfl⟩
  change H.monodromy a.toPath x = x ↔ H'.monodromy a.toPath y = y
  have hh : D.reduce m b (H.monodromy a.toPath x).val = (H'.monodromy a.toPath y).val :=
    monodromy_natural H H' (D.continuous_reduce m b) (fun _ => rfl) a.toPath x
  exact ⟨fun h₁ => Subtype.ext (hh.symm.trans (congrArg (D.reduce m b ∘ Subtype.val) h₁)),
    fun h₂ => Subtype.ext (h (hh.trans (congrArg Subtype.val h₂)))⟩

end Family

end
end ZilberPink.Energy.Characters
