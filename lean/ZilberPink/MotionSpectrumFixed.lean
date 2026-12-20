import ZilberPink.MotionSpectrumCriterion
import ZilberPink.ReturnTraceCountable
import ZilberPink.InfinitesimalArithmetic

/-!
# On algebraic punctures the moving omission test is equivalent to descent of the connection
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

open LogDegree
variable {V : Variation (model P) r} (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hx : IsAlgebraic ℚ x.val)

include hp hx in
theorem arithmetic_iff_omissions : ArithmeticConnection V ↔ OmitsDisks V x := by
  obtain ⟨S,_,hg⟩ := exists_generating_loops _ x
  constructor
  · intro h
    apply (omitsDisks_iff_spectrum hx).mpr
    intro A d R hn σ y e hy
    rw [moved_spectrum,← hy,σ.fix hx,image_fixed hp σ]
    have hh := trace_of_arithmetic hp R hn.fitted.logarithmicEnds hg h σ
    apply Subset.antisymm
    · rintro _ ⟨y,γ,hy,rfl⟩
      have he := Subtype.ext hy
      subst y
      exact ⟨_,(hh γ).symm⟩
    rintro _ ⟨g,rfl⟩
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    subst g
    exact ⟨x,γ,rfl,hh γ⟩
  intro h
  obtain ⟨A,d,R,hn,he⟩ := exists_spectrum_presentation hx (h.aligns hx)
  apply (iff_countable_short hp R hn.fitted.logarithmicEnds hg hx).mpr
  intro γ _
  apply ((countable_range (fun n : ℤ => (n:ℂ))).mono (bettiSpectrum_integral V x)).mono
  rintro _ ⟨σ,rfl⟩
  rw [← he σ,image_fixed hp σ]
  exact ⟨x,γ,rfl,rfl⟩

end
end ZilberPink.ScottMotion
