import ZilberPink.CharacterSlidePresentation
import ZilberPink.MotionSitesAdjoints

/-! Comparison of all ordinary characters from any initial mark, by moving it to an algebraic point. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Equations.Filtered

variable {P : Finset ℂ} {x : punctured P} {V : Variation (model P) r}
  {A : ℂ → Mat r} {d : Fin r → ℤ} (C : Realization V A) (hn : NormalSplit P A d)

theorem exists_slide_of_countable (hc : CountableTraces V x) (σ : ArithmeticAut)
    (y : punctured (P.image σ)) (hy : σ x.val = y.val) :
    ∃ e : Change ⟨P,x⟩ ⟨P.image σ,y⟩, Slide e ∧ (∀ t ∈ P, e.map t = σ t) ∧
      ∀ g, (moved C hn σ e g).trace = (V.loopMatrices (classicalLine P) x g).trace := by
  let w := defaultMark P
  have hw : IsAlgebraic ℚ w.val := defaultMark_algebraic P
  let v : punctured (P.image σ) := ⟨σ w.val,fun h => by
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
    exact w.property (σ.injective he ▸ ht)⟩
  obtain ⟨a,ha,hu,hg⟩ := exists_slide C hn ((countableTraces_change hc w).aligns hw) hw σ v rfl
  obtain ⟨f,hf⟩ := exists_markSlide w x
  obtain ⟨z,e,hz,he,ht,hh⟩ := hf.transfer C hn σ a ha hu
  have hyz : z = y := Subtype.ext (hz.symm.trans hy)
  subst z
  refine ⟨e,he,ht,?_⟩
  intro g
  obtain ⟨u,rfl⟩ := f.loops.surjective g
  rw [hh,hg,hf.betti]

end
end ZilberPink.CharacterSlide
