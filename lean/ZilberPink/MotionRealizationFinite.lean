import ZilberPink.MotionRealizationBounded
import ZilberPink.AACDeligne

/-!
# Finitely many tests across all Hodge data for a fixed line and rank
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {x : punctured P}
    {A B : ℂ → Mat r} {V W : Variation (model P) r} {d f : Fin r → ℤ}
    (C : Realization V A) (D : Realization W B) (hA : NormalSplit P A d) (hB : NormalSplit P B f)

open Equations.Filtered

/-- Finitely many complete functions of the ordinary point and its based
loops occur at fixed rank on a fixed punctured line. The individual sets
of moving values need not be finite. -/
theorem finite_readings (P : Finset ℂ) (r : ℕ) :
    (range fun V : Variation (model P) r => readings V).Finite := by
  obtain ⟨L,hL⟩ := (model P).finite_rational_systems (smooth P) r
  refine (L.finite_toSet.image readings).subset ?_
  rintro _ ⟨V,rfl⟩
  obtain ⟨W,hW,h⟩ := hL V
  have he : V.EqualLoopTraces W := fun z => (V.loop_trace_iff_rationalTransportIso W z (smooth P)).mpr h
  exact ⟨W,hW,(readings_congr he).symm⟩

/-- The witnesses can be taken inside any selected class of variations.
The choice is independent of the ordinary point and the test loops. -/
theorem finite_representatives (S : Set (Variation (model P) r)) :
    ∃ L : Finset (Variation (model P) r), (L : Set _) ⊆ S ∧
      ∀ V ∈ S, ∃ W ∈ L, readings V = readings W := by
  classical
  let T := readings '' S
  letI : Fintype T := ((finite_readings P r).subset (image_subset_range _ _)).fintype
  choose F hF hf using (show ∀ u : T, ∃ W ∈ S, readings W = u.val from fun u => u.property)
  refine ⟨Finset.univ.image F,?_,?_⟩
  · intro W hW
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hW
    exact hF u
  intro V hV
  let u : T := ⟨readings V,V,hV,rfl⟩
  exact ⟨F u,Finset.mem_image_of_mem _ (Finset.mem_univ u),(hf u).symm⟩

theorem finite_omission_test (S : Set (Variation (model P) r)) :
    ∃ L : Finset (Variation (model P) r), (L : Set _) ⊆ S ∧ ∀ x : punctured P,
      ((∀ V ∈ S, OmitsDisks V x) ↔ ∀ W ∈ L, ∃ T, DetectsTraces x r T ∧
        ∀ γ ∈ T, ¬ FillsDisk (readings W x γ).1 (readings W x γ).2) := by
  obtain ⟨L,hL,h⟩ := finite_representatives S
  refine ⟨L,hL,fun x => ⟨fun ha W hW => omitsDisks_iff_readings.mp (ha W (hL hW)),?_⟩⟩
  intro ha V hV
  obtain ⟨W,hW,he⟩ := h V hV
  rw [omitsDisks_iff_readings,he]
  exact ha W hW

end
end ZilberPink.ScottMotion
