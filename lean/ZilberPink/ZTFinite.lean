import ZilberPink.ZTCharacter
import ZilberPink.ZTExponential
import ZilberPink.ZXPencil
import ZilberPink.YFBounded

/-!
# Finitely many characters at fixed rank

For each loop the trace bound is uniform over all weights,
Hodge numbers, polarizations and markings. To conclude
finiteness of whole characters we use a finite alphabet.
-/

namespace ZilberPink.Coordinates.TraceBound

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (hs : M.Smooth) {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) (w : Y) (r : ℕ)

include hs

theorem uniform_trace (a : FundamentalGroup Y w) :
    ∃ B : ℝ, ∀ V : Variation M r, |(V.pointedCharacter e w a : ℝ)| ≤ B := by
  obtain ⟨t, _, ht⟩ := FixedPart.uniform_goodPencil r
  obtain ⟨b, hb, h⟩ := loop_growth hs e w a
  refine ⟨r * b^(-t⁻¹), fun V => ?_⟩
  obtain ⟨D, hD, he⟩ := ht V.weight V.label
  have he' := (h V D hD).trace_bound (Real.rpow_pos_of_pos hb _)
  rwa [V.pointedCharacter_spec, Complex.norm_intCast, he] at he'

theorem finite_characters {S : Set (FundamentalGroup Y w)} (hS : S.Finite) (hg : Submonoid.closure S = ⊤) :
    (range (fun V : Variation M r => V.pointedCharacter e w)).Finite := by
  choose B hB using uniform_trace hs e w r
  obtain ⟨t, ht⟩ := ((Energy.finite_tests hS (2*r^2)).image B).bddAbove
  refine (Energy.boundedCharacters_finite hS hg r (Real.log (1+t))).subset ?_
  rintro _ ⟨V, rfl⟩
  refine ⟨⟨V.loopMatrices e w, V.pointedCharacter_spec e w⟩, fun x hx => ?_⟩
  have hv : |(V.pointedCharacter e w x : ℝ)| ≤ t := (hB x V).trans (ht (mem_image_of_mem _ hx))
  exact Real.log_le_log (by positivity) (by linarith only [hv])

theorem finite_representatives {S : Set (FundamentalGroup Y w)} (hS : S.Finite)
    (hg : Submonoid.closure S = ⊤) (A : Set (Variation M r)) :
    ∃ L : Finset (Variation M r), (↑L : Set (Variation M r)) ⊆ A ∧
      ∀ V ∈ A, ∃ W ∈ L, V.pointedCharacter e w = W.pointedCharacter e w := by
  classical
  let f := fun V : Variation M r => V.pointedCharacter e w
  have hf : (f '' A).Finite := (finite_characters hs e w r hS hg).subset (image_subset_range _ _)
  letI : Fintype (f '' A) := hf.fintype
  choose g h h' using fun χ : f '' A => χ.property
  refine ⟨Finset.univ.image g, ?_, fun V hV => ?_⟩
  · intro W hW
    obtain ⟨χ, _, rfl⟩ := Finset.mem_image.mp hW
    exact h χ
  let χ : f '' A := ⟨_, mem_image_of_mem f hV⟩
  exact ⟨g χ, Finset.mem_image_of_mem _ (Finset.mem_univ χ), (h' χ).symm⟩

end ZilberPink.Coordinates.TraceBound
