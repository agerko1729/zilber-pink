import ZilberPink.MotionSitesSlide
import ZilberPink.MotionRealizationBounded

/-!
# Simultaneous equality of moving trace sets after changing the mark
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x y z : punctured P}
    {e : Change ⟨P,x⟩ ⟨P,y⟩} {f : Change ⟨P,y⟩ ⟨P,z⟩}

open Equations.Filtered
variable {r : ℕ} {V : Variation (model P) r} {A : ℂ → Mat r} (C : Realization V A)
    {d : Fin r → ℤ} (hA : NormalSplit P A d)

theorem MarkSlide.betti (he : MarkSlide e) (g : FundamentalGroup (punctured P) x) :
    (V.loopMatrices (classicalLine P) y (e.loops g)).trace =
      (V.loopMatrices (classicalLine P) x g).trace := by
  let C := (chosenModel V).realization
  have ha : AnalyticOnNhd ℂ (chosenModel V).coeff (punctured P) := fun _ ht => C.analytic_connection ht
  rw [←ScottMotion.betti C ha,←ScottMotion.betti C ha,returnRep_trace ha y,returnRep_trace ha x,he.trace]

/-- Compose a slide representing the conjugation with a change of mark on
each plane. The second change can depend on the field automorphism. -/
theorem MarkSlide.transfer (he : MarkSlide e) (σ : ArithmeticAut) {u : punctured (P.image σ)}
    (a : Change ⟨P,x⟩ ⟨P.image σ,u⟩) (hs : MeridianOrbit.Slide a) (hm : ∀ t ∈ P, a.map t = σ t) :
    ∃ (v : punctured (P.image σ)) (b : Change ⟨P,y⟩ ⟨P.image σ,v⟩),
      σ y.val = v.val ∧ MeridianOrbit.Slide b ∧ (∀ t ∈ P, b.map t = σ t) ∧
      ∀ g : FundamentalGroup (punctured P) x, (moved C hA σ b (e.loops g)).trace = (moved C hA σ a g).trace := by
  have hv : σ y.val ∉ P.image σ := by
    rintro h
    obtain ⟨t,ht,h⟩ := Finset.mem_image.mp h
    exact y.property (σ.injective h ▸ ht)
  let v : punctured (P.image σ) := ⟨σ y.val,hv⟩
  obtain ⟨f,hf⟩ := exists_markSlide u v
  let b := e.symm.trans (a.trans f)
  refine ⟨v,b,rfl,he.slide.symm.trans (hs.trans hf.slide),?_,?_⟩
  · intro t ht
    change f.map (a.map (e.symm.map t)) = σ t
    rw [he.symm.fixes t ht,hm t ht,hf.fixes _ (Finset.mem_image_of_mem σ ht)]
  intro g
  have hh : b.loops (e.loops g) = f.loops (a.loops g) := by
    simp only [b,Change.loops_trans,Change.loops_symm,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  let H := analytic_image hA σ
  change (returnRep H v (initial_map_det y C σ) (b.loops (e.loops g))).trace =
    (returnRep H u (initial_map_det x C σ) (a.loops g)).trace
  rw [hh,returnRep_trace H v,returnRep_trace H u,hf.trace]

theorem MarkSlide.values_subset (he : MarkSlide e) (γ : Path x x) :
    movingValues C hA γ ⊆ movingValues C hA (e.onPath γ) := by
  rintro _ ⟨σ,u,a,_,hs,hm,rfl⟩
  obtain ⟨v,b,hv,hs,hm,h⟩ := he.transfer C hA σ a hs hm
  exact ⟨σ,v,b,hv,hs,hm,by rw [←Change.loops_apply,h]⟩

theorem MarkSlide.values (he : MarkSlide e) (γ : Path x x) :
    movingValues C hA (e.onPath γ) = movingValues C hA γ := by
  refine subset_antisymm ?_ (he.values_subset C hA γ)
  have h := he.symm.values_subset C hA (e.onPath γ)
  have hg : e.symm.onPath (e.onPath γ) = γ := by
    apply Path.ext
    funext t
    exact Subtype.ext (e.map.symm_apply_apply (γ t).val)
  rwa [hg] at h

theorem MarkSlide.readings (he : MarkSlide e) (γ : Path x x) :
    ScottMotion.readings V y (e.onPath γ) = ScottMotion.readings V x γ := by
  apply Prod.ext
  · exact he.values _ _ γ
  change (V.loopMatrices (classicalLine P) y (.fromPath (.mk (e.onPath γ)))).trace = _
  rw [←Change.loops_apply,he.betti]
  rfl

end
end ZilberPink.ScottMotion
