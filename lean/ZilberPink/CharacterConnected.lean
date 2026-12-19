import ZilberPink.CharacterReduction

/-!
# The orbit covering is path connected and reduction is onto
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

variable {A : Type*} [LocPathConnectedSpace B] (b : (D.sheets A).Total)
namespace Family

def includeSystem := (D.system b).lift (D.sheets A) (fun _ u => u.val)

theorem continuous_include : Continuous (D.includeSystem b) :=
  (D.system b).continuous_lift _ _ fun _ _ _ _ _ => rfl

theorem injective_include : Injective (D.includeSystem b) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have he : x = y := congrArg Sheets.Total.proj h
  subst y
  exact congrArg (Sheets.Total.mk x) (Subtype.ext (eq_of_heq (Sheets.Total.mk.inj h).2))

theorem joined_start (u : (D.system b).Total) : Joined (D.start b) u := by
  obtain ⟨γ⟩ := show Joined b (D.includeSystem b u) from u.label.property
  let β := γ.map (D.sheets A).continuous_proj
  let H := (D.system b).covering
  let F := H.liftPath β.toContinuousMap (D.start b) β.source
  have hF : F 0 = D.start b := H.liftPath_zero ..
  have h₀ : (D.includeSystem b ∘ F) 0 = γ 0 := by
    rw [comp_apply,hF,γ.source]
    rfl
  have he : Sheets.Total.proj ∘ (D.includeSystem b ∘ F) = Sheets.Total.proj ∘ γ :=
    H.liftPath_lifts β.toContinuousMap (D.start b) β.source
  have ht := (D.sheets A).covering.eq_of_comp_eq ((D.continuous_include b).comp F.continuous)
    γ.continuous he _ h₀
  exact ⟨⟨F,hF,D.injective_include b ((congrFun ht 1).trans γ.target)⟩⟩

theorem surjective_mapSystem {A' : Type*} (f : A → A') : Surjective (D.mapSystem f b) := by
  intro u
  let c := D.mapRaw f b
  obtain ⟨γ⟩ := D.joined_start c u
  let β := γ.map (D.system c).continuous_proj
  let H := (D.system b).covering
  let F := H.liftPath β.toContinuousMap (D.start b) β.source
  have hF : F 0 = D.start b := H.liftPath_zero ..
  have h₀ : (D.mapSystem f b ∘ F) 0 = γ 0 := by rw [comp_apply,hF,γ.source]; rfl
  have he : Sheets.Total.proj ∘ (D.mapSystem f b ∘ F) = Sheets.Total.proj ∘ γ :=
    H.liftPath_lifts β.toContinuousMap (D.start b) β.source
  have ht := (D.system c).covering.eq_of_comp_eq ((D.continuous_mapSystem f b).comp F.continuous)
    γ.continuous he _ h₀
  exact ⟨F 1,(congrFun ht 1).trans γ.target⟩

end Family

end
end ZilberPink.Energy.Characters
