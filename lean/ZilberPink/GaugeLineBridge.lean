import ZilberPink.GaugeLineSteps
import ZilberPink.ACXRealization

/-!
# Transferring a rectangular filtered Lie isomorphism to the coefficient space
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

open AffineLine
variable {P : Finset ℂ} {r s t : ℕ} {a : Fin r → ℤ} {A B : Data r}
    {b : Fin s → ℤ} {c : Fin t → ℤ} {U : Data s} {W : Data t}

theorem transfer (hs : s = r) (ht : t = r) (hb : HEq b a) (hc : HEq c a) (hu : HEq U A) (hw : HEq W B)
    (f : ℂ → Matrix (Fin t) (Fin s) ℂ) (g : ℂ → Matrix (Fin s) (Fin t) ℂ)
    (hf : Horizontal P (U none) (W none) f) (hg : Horizontal P (W none) (U none) g)
    (hrf : Regular P f) (hrg : Regular P g)
    (hi : ∀ x : Space P, g (coord x) * f (coord x) = 1 ∧ f (coord x) * g (coord x) = 1 ∧
      (∀ p, (f (coord x)).mulVec '' step b 1 p = step c 1 p) ∧
      ∀ u v, (f (coord x)).mulVec (bracket U (coord x) u v) =
        bracket W (coord x) ((f (coord x)).mulVec u) ((f (coord x)).mulVec v)) :
    Iso P a A B := by
  subst s
  subst t
  cases eq_of_heq hb
  cases eq_of_heq hc
  cases eq_of_heq hu
  cases eq_of_heq hw
  exact iso_of_comparison hf hg hrf hrg (fun z hz => ⟨(hi (of z hz)).1,(hi (of z hz)).2.1⟩)
    (fun z hz => (hi (of z hz)).2.2.1) (fun z hz => (hi (of z hz)).2.2.2)

end FilteredLine
end
end ZilberPink.Fuchsian
