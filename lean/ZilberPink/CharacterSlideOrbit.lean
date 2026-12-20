import ZilberPink.CharacterSlideMark
import ZilberPink.AdjointMotionEquivalence
import ZilberPink.MotionSpectrumCriterion

/-! Comparison of the whole arithmetic character set with the ordinary orbit under site-fixing slides. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Equations.Filtered AdjointMotion

variable {P : Finset ℂ} {x : punctured P} {V : Variation (model P) r}
  {A : ℂ → Mat r} {d : Fin r → ℤ} (C : Realization V A) (hn : NormalSplit P A d)

def orbit (V : Variation (model P) r) (x : punctured P) : Set (FundamentalGroup (punctured P) x → ℂ) :=
  {χ | ∃ e : Change ⟨P,x⟩ ⟨P,x⟩, Slide e ∧ (∀ t ∈ P, e.map t = t) ∧
      ∀ g, χ g = (V.loopMatrices (classicalLine P) x (e.loops g)).trace}

def conjugateOrbit (x : punctured P) (σ : ArithmeticAut) (y : punctured (P.image σ)) :
    Set (FundamentalGroup (punctured P) x → ℂ) :=
  {χ | ∃ e : Change ⟨P,x⟩ ⟨P.image σ,y⟩, Slide e ∧ (∀ t ∈ P, e.map t = σ t) ∧
      ∀ g, χ g = (moved C hn σ e g).trace}

theorem conjugateOrbit_eq (hm : CountableTraces V x)
    (σ : ArithmeticAut) (y : punctured (P.image σ)) (hy : σ x.val = y.val) :
    conjugateOrbit C hn x σ y = orbit V x := by
  obtain ⟨e,he,hu,h⟩ := exists_slide_of_countable C hn hm σ y hy
  ext χ
  constructor
  · rintro ⟨f,hf,hv,hg⟩
    refine ⟨f.trans e.symm,hf.trans he.symm,fun t ht => ?_,fun g => ?_⟩
    · change e.map.symm (f.map t) = t
      rw [hv t ht,←hu t ht,e.map.symm_apply_apply]
    rw [hg,←h,Change.loops_trans,Change.loops_symm]
    exact congrArg (fun t => (returnRep (ScottMotion.analytic_image hn σ) y
      (ConjugateReturn.initial_map_det x C σ) t).trace) (e.loops.apply_symm_apply _).symm
  rintro ⟨f,hf,hv,hg⟩
  refine ⟨f.trans e,hf.trans he,fun t ht => ?_,fun g => ?_⟩
  · change e.map (f.map t) = σ t
    rw [hv t ht,hu t ht]
  rw [hg,←h]
  simp only [moved,Change.loops_trans]
  rfl

theorem characters_eq (hm : CountableTraces V x) :
    characters C hn x = orbit V x := by
  ext χ
  constructor
  · rintro ⟨a,rfl⟩
    rw [←conjugateOrbit_eq C hn hm a.σ a.y a.mark]
    exact ⟨a.e,a.slide,a.sites,fun _ => rfl⟩
  let σ : ArithmeticAut := 1
  let y : punctured (P.image σ) := ⟨σ x.val,fun h => by
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
    exact x.property (σ.injective he ▸ ht)⟩
  rw [←conjugateOrbit_eq C hn hm σ y rfl]
  rintro ⟨e,he,ht,hg⟩
  exact ⟨⟨σ,y,e,rfl,he,ht⟩,funext fun g => (hg g).symm⟩

theorem finite_characters_iff (x : punctured P) :
    (characters C hn x).Finite ↔ CountableTraces V x ∧ (orbit V x).Finite := by
  constructor
  · intro h
    have hc := (countableTraces_iff_one C hn).mpr ((countable_characters_iff C hn x).mp h.countable)
    exact ⟨hc,characters_eq C hn hc ▸ h⟩
  rintro ⟨hc,hf⟩
  rw [characters_eq C hn hc]
  exact hf

end
end ZilberPink.CharacterSlide
