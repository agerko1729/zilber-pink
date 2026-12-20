import ZilberPink.GaugeLineMoving
import ZilberPink.GaugeLineDescent

/-!
# Arithmetic moving realizations are equivalent to realizability of their conjugates
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open AffineLine
variable {z : Space P}

def HasSource (z : Space P) (a : Fin r → ℤ) (A : Data r) :=
  ∃ B, Nonempty (Source z a B) ∧ Iso P a B A

theorem finite_representatives {I : Type} (X : I → Data r) (h : ∀ i, HasSource z a (X i)) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, Iso P a (X j) (X i) := by
  classical
  choose B hb he using h
  let S (i : I) := (hb i).some
  let f (i : I) := (S i).split.movingCharacter
  have hs : (range f).Finite :=
    Variation.MonodromySplit.finite_movingCharacters (fun i => (S i).split) (fun i => (S i).size.le)
  letI := hs.fintype
  choose g hg using fun x : range f => x.property
  refine ⟨Finset.univ.image g,fun i => ?_⟩
  let x : range f := ⟨f i,mem_range_self i⟩
  exact ⟨g x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,
    ((he (g x)).symm.trans ((S (g x)).iso (S i) (hg x))).trans (he i)⟩

/-- Here it is the *filtered Lie connection* after scalar conjugation
that must admit a moving realization. No assertion that this hypothesis
holds for every VHS is built into the source definition. -/
theorem model_iff_conjugate_sources (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hr : RationalInParameter P A) (hv : HasSource z a A) :
    ArithmeticModel P a A ↔ ∀ σ, HasSource z a (act A σ) := by
  constructor
  · rintro h σ
    obtain ⟨B,hb,hi⟩ := hv
    exact ⟨B,hb,hi.trans (h.invariant hp σ)⟩
  intro h
  obtain ⟨T,ht⟩ := finite_representatives (act A) h
  apply (arithmeticModel_iff_countable hp hr).mpr
  refine ⟨act A '' (T : Set ArithmeticAut), (T.finite_toSet.image _).countable,fun σ => ?_⟩
  obtain ⟨τ,hτ,hs⟩ := ht σ
  exact ⟨_,mem_image_of_mem _ hτ,hs⟩

theorem Presents.model_iff {n : ℕ} {V : Variation (model P) n} {D : V.MonodromySplit (smooth P) z}
    {b : Fin D.s → ℤ} {U : Data D.s} (h : Presents D b U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    ArithmeticModel P b U ↔ ∀ σ, HasSource z b (act U σ) :=
  model_iff_conjugate_sources hp h.1 ⟨U,⟨h.source⟩,Iso.refl _⟩

end FilteredLine
end
end ZilberPink.Fuchsian
