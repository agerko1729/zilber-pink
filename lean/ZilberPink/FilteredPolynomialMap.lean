import ZilberPink.FilteredPolynomialSystem

/-!
# Specialization of the cleared paired and transverse equations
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

variable (D E : Polynomial K) (U V W : PM r K)

theorem spec_smul : specialize φ (D • U) = D.map φ • specialize φ U :=
  Matrix.ext fun _ _ => Polynomial.map_mul φ

theorem spec_transpose : specialize φ U.transpose = (specialize φ U).transpose := rfl

theorem spec_adjugate : specialize φ U.adjugate = (specialize φ U).adjugate :=
  (Polynomial.mapRingHom φ).map_adjugate _

theorem spec_derivative : specialize φ (U.map Polynomial.derivative) = (specialize φ U).map Polynomial.derivative :=
  Matrix.ext fun _ _ => (Polynomial.derivative_map _ _).symm

theorem spec_form : specialize φ (formOp D E U V) = formOp (D.map φ) (E.map φ) (specialize φ U) (specialize φ V) := by
  simp only [formOp,map_add,map_sub,map_mul,spec_smul,spec_derivative,spec_transpose,← Polynomial.derivative_map]

theorem spec_drop : specialize φ (dropOp D U W) = dropOp (D.map φ) (specialize φ U) (specialize φ W) := by
  simp only [dropOp,map_mul,map_sub,spec_smul,spec_derivative,spec_adjugate]

theorem spec_pair : specialize φ (pairOp V W) = pairOp (specialize φ V) (specialize φ W) := by
  simp only [pairOp,map_mul,spec_transpose]

theorem spec_det : (specialize φ W).det = W.det.map φ := ((Polynomial.mapRingHom φ).map_det _).symm

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
