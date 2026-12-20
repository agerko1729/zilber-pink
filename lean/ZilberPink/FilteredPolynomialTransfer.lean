import ZilberPink.FilteredPolynomialMap
import ZilberPink.FilteredPolynomialTest
import ZilberPink.InfinitesimalSpecialization

/-!
# The filtered polynomial conditions descend along specializations
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

namespace Filtered

variable {N Q B : PolMat r} {t : ℂ} {a : Fin r → ℤ} {w : ℤ}

variable {φ} {ψ : K →+* ℂ} {D E : Polynomial K} {U V W : PM r K}

theorem poly_eq (h : Specializes φ ψ) (he : D.map φ = E.map φ) : D.map ψ = E.map ψ := by
  ext k
  have ht := congrArg (fun q : Polynomial ℂ => q.coeff k) he
  simp only [Polynomial.coeff_map] at ht ⊢
  exact h.eq ht

theorem spec_zero (h : Specializes φ ψ) {i j : Fin r} (he : specialize φ U i j = 0) :
    specialize ψ U i j = 0 := by
  change (U i j).map φ = 0 at he
  change (U i j).map ψ = 0
  simpa only [Polynomial.map_zero] using
    (poly_eq h (E := 0) (by rw [Polynomial.map_zero];exact he))

theorem transfer (h : Specializes φ ψ)
    (he : Conditions a w (D.map φ) (specialize φ U) e (specialize φ V) (specialize φ W)) :
    Conditions a w (D.map ψ) (specialize ψ U) e (specialize ψ V) (specialize ψ W) := by
  constructor
  · have ht := he.constant
    rw [spec_det,Polynomial.coeff_map,← Polynomial.map_C] at ht ⊢
    exact poly_eq h ht
  · have ht := he.form
    rw [← Polynomial.map_pow,← spec_form] at ht ⊢
    apply Matrix.ext
    intro i j
    exact spec_zero h (congrArg (fun Z : PolMat r => Z i j) ht)
  · intro i j hij
    have ht := he.drop i j hij
    rw [← spec_drop] at ht ⊢
    exact spec_zero h ht
  intro i j hij
  have ht := he.pair i j hij
  rw [← spec_pair] at ht ⊢
  exact spec_zero h ht

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
