import ZilberPink.SpinJetCompare
import ZilberPink.SpinRotateIsometry

/-!
# Projective compatibility of a correction with local rational symmetries
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

def Neutral (Q : Square 3 ℚ) (v : ℂ → Vec 3) (D : ℂ → Mat 3) (x : ℂ) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ L ∈ 𝓝 (1 : Mat 3), ∀ R : RationalChange 3, Isom Q R → R.l ∈ L →
    ∀ t ∈ U, ∀ s ∈ U, (∃ c : ℂ, R.l.mulVec (v t) = c • v s) → ∃ c : ℂ, deltaAction D R.l t s = c • R.l

theorem Neutral.near {Q : Square 3 ℚ} {v : ℂ → Vec 3} {D : ℂ → Mat 3} {x : ℂ} (h : Neutral Q v D x) :
    ∀ᶠ t in 𝓝 x, Neutral Q v D t := by
  obtain ⟨U,hU,h⟩ := h
  have hu : ∀ᶠ t in 𝓝 x, t ∈ U := hU
  exact hu.eventually_nhds.mono fun y hy => ⟨U,hy,h⟩

end
end ZilberPink.Fuchsian.SpinSquare
