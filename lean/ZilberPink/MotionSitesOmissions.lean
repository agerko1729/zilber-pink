import ZilberPink.MotionSitesValues

/-!
# The disk omission and countability criteria are independent of the mark
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x y z : punctured P}
    {e : Change ⟨P,x⟩ ⟨P,y⟩} {f : Change ⟨P,y⟩ ⟨P,z⟩}

open Equations.Filtered
variable {r : ℕ} {V : Variation (model P) r}

theorem map_detectsTraces {S : Set (Path x x)} (h : DetectsTraces x r S)
    (e : Change ⟨P,x⟩ ⟨P,y⟩) : DetectsTraces y r (e.onPath '' S) := by
  refine ⟨h.1.image _,fun ρ τ hh g => ?_⟩
  obtain ⟨v,rfl⟩ := e.loops.surjective g
  refine h.2 (ρ.comp e.loops.toMonoidHom) (τ.comp e.loops.toMonoidHom) ?_ v
  intro γ hγ
  have he := hh _ (mem_image_of_mem e.onPath hγ)
  rwa [← Change.loops_apply] at he

theorem omitsDisks_change (h : OmitsDisks V x) (y : punctured P) : OmitsDisks V y := by
  obtain ⟨e,he⟩ := exists_markSlide x y
  obtain ⟨S,hS,ht⟩ := omitsDisks_iff_readings.mp h
  refine omitsDisks_iff_readings.mpr ⟨_,map_detectsTraces hS e,?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  rw [he.readings]
  exact ht γ hγ

theorem omitsDisks_iff_at (x y : punctured P) : OmitsDisks V x ↔ OmitsDisks V y :=
  ⟨fun h => omitsDisks_change h y,fun h => omitsDisks_change h x⟩

theorem countableTraces_change (h : CountableTraces V x) (y : punctured P) : CountableTraces V y := by
  obtain ⟨e,he⟩ := exists_markSlide y x
  apply countableTraces_iff_readings.mpr
  intro γ
  rw [← he.readings]
  exact countableTraces_iff_readings.mp h _

theorem countableTraces_iff_at (x y : punctured P) : CountableTraces V x ↔ CountableTraces V y :=
  ⟨fun h => countableTraces_change h y,fun h => countableTraces_change h x⟩

end
end ZilberPink.ScottMotion
