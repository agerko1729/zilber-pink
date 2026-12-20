import ZilberPink.RealCMLeading
import ZilberPink.RealCMOptima

/-!
# Finiteness on inputs cut out by leading forms with no real common root
-/

namespace ZilberPink.Legendre.RealCM

open Set Coordinates ModelObj TriangleCusp Factors
noncomputable section
variable {k : ℕ} {Y : Subvariety (power k).X}

theorem finite_optima_of_leading {E : Set (Poly k)} (hd : (joint k).V.data.e Y ≤ 1)
    (hi : ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x ∈ zeros E)
    (he : SeparatesReal E) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite :=
  finite_optima hd hi (finite_of_leading he)

theorem hypersurface_of_rational_leading (hd : (k:ℤ) ≤ sdim Y + 1) (p : Poly k)
    (hi : ∀ x ∈ (Y : Set (power k).X), MvPolynomial.eval (js (origin.slot line k) x) p = 0)
    (hr : ∀ i, ∃ q : ℚ, (q : ℂ) = (leading p).coeff i)
    (ha : ∀ v : Vec k, ‖v‖ = 1 → (∀ i, (v i).im = 0) → MvPolynomial.eval v (leading p) ≠ 0) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  apply finite_optima_of_leading (E:={p}) (defect_hypersurface hd)
  · rintro x hx _ rfl
    exact hi x hx
  exact separatesReal_of_rational fun v hv hu => ⟨p,rfl,hr,ha v hv hu⟩

end
end ZilberPink.Legendre.RealCM
