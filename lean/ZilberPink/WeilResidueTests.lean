import ZilberPink.WeilResidueCharacters
import ZilberPink.WeilResidueFinite
import ZilberPink.CharacterDyadicReduction
import ZilberPink.AAITraceOrbit

/-!
# Reading the full reduced trace from short ordinary words

Substitutions act on the profinite completion. The ordinary
generators suffice for every precision with the same cutoff,
including for representations whose reductions lose rank.
-/

namespace ZilberPink.Trace.ShortWords

open Function Set
noncomputable section

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) ℤ)
    (α : Γ →* MulAut (Completion G)) (hc : ∀ g, Continuous (α g)) {S : Set G}
    (hg : Submonoid.closure S = ⊤)

def conjugates : Set (Completion G → ℤ_[2]) := range (fun g : Γ => dyadicCharacter ρ ∘ α g⁻¹)

def reducedConjugates (m : ℕ) : Set (Completion G → ZMod (2^m)) := reduction m '' conjugates ρ α

def readWords (S : Set G) (r m : ℕ) (χ : Completion G → ZMod (2^m)) :
    Energy.tests S (2*r^2) → ZMod (2^m) := fun g => χ (eta G g.val)

include hc hg in
theorem readWords_injOn (m : ℕ) : InjOn (readWords S r m) (reducedConjugates ρ α m) := by
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩ _ ⟨_,⟨v,rfl⟩,rfl⟩ he
  have ht (w : Γ) : Continuous (reduction m (dyadicCharacter ρ ∘ α w⁻¹)) :=
    (Energy.Characters.continuous_reduction m).comp ((dyadicCharacter_continuous ρ).comp (hc _))
  apply (dense_eta G).equalizer (ht u) (ht v)
  funext a
  let τ := fun w : Γ => (completedMatrices ρ).comp ((α w⁻¹).toMonoidHom.comp (eta G))
  exact trace_eq_mod (PadicInt.toZModPow m) (τ u) (τ v) hg (fun g hg' => congrFun he ⟨g,hg'⟩) a

include hc hg in
theorem finite_reducedConjugates (hS : S.Finite) (m : ℕ) : (reducedConjugates ρ α m).Finite := by
  haveI := (Energy.finite_tests hS (2*r^2)).to_subtype
  exact Finite.of_injOn (mapsTo_univ _ _) (readWords_injOn ρ α hc hg m) finite_univ

/-- Each short test may use an independent integral system. -/
def matched (S : Set G) (D : Set (G → ℤ)) (m : ℕ) : Set (Completion G → ZMod (2^m)) :=
  {χ ∈ reducedConjugates ρ α m | ∀ a ∈ Energy.tests S (2*r^2), ∃ d ∈ D, χ (eta G a) = (d a : ZMod (2^m))}

include hc hg in
theorem matched_bound (hS : S.Finite) {D : Set (G → ℤ)} (hD : D.Finite) (m : ℕ) :
    (matched ρ α S D m).ncard ≤ Nat.card (Energy.tests S (2*r^2) → D) := by
  classical
  let W := Energy.tests S (2*r^2)
  haveI : Finite W := (Energy.finite_tests hS (2*r^2)).to_subtype
  haveI : Finite D := hD.to_subtype
  let f := fun (χ : matched ρ α S D m) (a : W) =>
    (⟨(χ.property.2 a.val a.property).choose,(χ.property.2 a.val a.property).choose_spec.1⟩ : D)
  have hf (χ : matched ρ α S D m) (a : W) :
      readWords S r m χ.val a = ((f χ a).val a.val : ZMod (2^m)) :=
    (χ.property.2 a.val a.property).choose_spec.2
  have hi : Injective f := by
    intro x y h
    apply Subtype.ext
    refine readWords_injOn ρ α hc hg m x.property.1 y.property.1 ?_
    funext a
    rw [hf,hf,h]
  exact Nat.card_le_card_of_injective f hi

end
end ZilberPink.Trace.ShortWords
