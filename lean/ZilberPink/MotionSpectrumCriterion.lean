import ZilberPink.MotionSpectrumValues

/-!
# Equivalence of missing disk values, integral conjugate traces and preservation of spectra
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

open Energy.Characters LogDegree
variable {V : Variation (model P) r}

def IntegralMotion (V : Variation (model P) r) (x : punctured P) :=
  ∀ (A : ℂ → Mat r) (d : Fin r → ℤ) (R : Realization V A) (hn : NormalSplit P A d)
    (γ : Path x x), movingValues R hn γ ⊆ range (fun t : ℤ => (t:ℂ))

theorem PreservesSpectrum.integral (hc : PreservesSpectrum V x) : IntegralMotion V x := by
  rintro A d R hn γ t ⟨σ,y,e,hy,_,_,rfl⟩
  apply bettiSpectrum_integral V x
  rw [← hc _ _ R hn σ y e hy]
  exact mem_range_self _

theorem IntegralMotion.countable (hi : IntegralMotion V x) : CountableTraces V x := by
  intro A d R hn g
  refine ⟨range (fun t : ℤ => (t:ℂ)),countable_range _,?_⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  exact fun σ y e hy hs hu => hi _ _ R hn γ ⟨σ,y,e,hy,hs,hu,rfl⟩

variable (hx : IsAlgebraic ℚ x.val)
include hx

theorem omitsDisks_iff_spectrum : OmitsDisks V x ↔ PreservesSpectrum V x :=
  ⟨fun h => preservesSpectrum_of_motion hx (h.aligns hx),fun h => h.integral.countable.omitsDisks⟩

theorem omitsDisks_iff_integral : OmitsDisks V x ↔ IntegralMotion V x :=
  ⟨fun h => ((omitsDisks_iff_spectrum hx).mp h).integral,fun h => h.countable.omitsDisks⟩

theorem omitsDisks_iff_countable : OmitsDisks V x ↔ CountableTraces V x :=
  ⟨fun h => ((omitsDisks_iff_integral hx).mp h).countable,fun h => h.omitsDisks⟩

theorem omitsDisks_iff_aligned : OmitsDisks V x ↔ MotionAligns V x :=
  ⟨fun h => h.aligns hx,fun h => (omitsDisks_iff_spectrum hx).mpr (preservesSpectrum_of_motion hx h)⟩

end
end ZilberPink.ScottMotion
