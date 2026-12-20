import ZilberPink.IntegralCentersPoles
import ZilberPink.GaugeGenericTuple

/-!
# Conjugating the numerator, denominator and parameter tuple together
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

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open GaugeFamily
variable (σ : ArithmeticAut) (W : Slots d l → Ring h) (b : Vec h)

theorem basis_act : basis W (σ ∘ b) = σ.toRingHom ∘ basis W b :=
  funext fun i => GaugeDescent.value_act b (W i) σ

theorem scalar_act : scalarPart (basis W (σ ∘ b)) = (scalarPart (basis W b)).map σ.toRingHom := by
  rw [basis_act,map_scalarPart]

theorem numerator_act (i j) :
    matrixPart (basis W (σ ∘ b)) i j = (matrixPart (basis W b) i j).map σ.toRingHom := by
  rw [basis_act,← map_matrixPart]
  rfl

theorem coeff_act : coeff W (σ ∘ b) = conjugate σ (coeff W b) := by
  funext t
  obtain ⟨z,rfl⟩ := σ.surjective t
  rw [conjugate_apply]
  apply Matrix.ext
  intro i j
  change ((scalarPart (basis W (σ ∘ b))).eval (σ z))⁻¹ *
    (matrixPart (basis W (σ ∘ b)) i j).eval (σ z) =
    σ (((scalarPart (basis W b)).eval z)⁻¹ * (matrixPart (basis W b) i j).eval z)
  rw [scalar_act,numerator_act,map_mul,map_inv₀]
  exact congrArg₂ (fun u v : ℂ => u⁻¹ * v) (Polynomial.eval_map_apply σ.toRingHom z)
    (Polynomial.eval_map_apply σ.toRingHom z)

theorem map_polePolynomial (P : Finset ℂ) :
    (polePolynomial P).map σ.toRingHom = polePolynomial (P.image σ) := by
  unfold polePolynomial
  rw [Polynomial.map_prod,Finset.prod_image σ.injective.injOn]
  exact Finset.prod_congr rfl fun t _ => by simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C];rfl

theorem analytic_coeff_act (hd : scalarPart (basis W b) = polePolynomial P) :
    AnalyticOnNhd ℂ (conjugate σ (coeff W b)) (punctured (P.image σ)) := by
  rw [← coeff_act]
  have he : scalarPart (basis W (σ ∘ b)) = polePolynomial (P.image σ) := by rw [scalar_act,hd,map_polePolynomial]
  intro z hz
  exact (analytic_system he hz).comp (analyticAt_const.prod analyticAt_id)

theorem punctures_act {b q : ℕ} (a : Vec (size d l b q)) :
    punctures (polesOf d l b q) (σ ∘ a) = (punctures (polesOf d l b q) a).image σ := by
  unfold punctures
  rw [Finset.image_image]
  rfl


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
