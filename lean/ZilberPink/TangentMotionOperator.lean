import ZilberPink.TangentMotionFrame
import ZilberPink.TangentMotionBody
import ZilberPink.TangentMotionPolynomial

/-!
# Solvability of the inhomogeneous polynomial gauge equation with no frame condition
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

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

open ConstantRank GaugeFamily
variable {k : ℕ} (D : Specialization.Chart (source C 0) k)

/-- Only the normalized equation and the arithmetic relations of
its unmarked presentation occur. The initial frame is absent. -/
def PolynomialVelocities (P : Finset ℂ) (W : Slots d l → Ring h) {y : Vec h}
    (D : Specialization.Chart y k) : Prop :=
  let w := basis W y
  ∀ b : Vec k, ∃ Q, Profile d P.card Q ∧
    operator P (matrixPart w) Q = velocity (scalarPart w) (matrixPart w) (fderiv ℂ (basis W ∘ D.g) 0 b)

include H in
theorem HodgeChart.velocities_iff_operator :
    LiftsVelocities C W x.val D ↔ PolynomialVelocities P W D := by
  let w := active C (basis W) 0
  let g := fderiv ℂ (active C (basis W)) 0
  have hd := H.nearby.self_of_nhds.1
  have hc : P.card = l := by
    rw [← H.central,punctures,Finset.card_image_of_injective _ hd.distinct,Finset.card_fin]
  have hD : scalarPart w = polePolynomial P := hd.denominator.trans (congrArg polePolynomial H.central)
  have hn : NormalSplit P (fun t => system d l (w,t)) d := H.central ▸ hd.normal
  have hN : (framePart w).det ≠ 0 := hd.frame
  have hf (a : Vec n) : tangentMap (active C (basis W)) x.val 0 a = 0 ↔
      ∃ Q, Profile d P.card Q ∧ operator P (matrixPart w) Q = velocity (scalarPart w) (matrixPart w) (g a) ∧
        evaluate Q x.val = Fuchsian.poles P x.val • (framePart (g a) * (framePart w)⁻¹) :=
    polynomial_iff_operator w (g a) x hN hD hc hn
  constructor
  · intro h b
    obtain ⟨a,ha,hv⟩ := h b
    obtain ⟨Q,hQ,he,_⟩ := (hf a).mp hv
    exact ⟨Q,hQ,he.trans (velocity_eq_of_source D W ha)⟩
  intro h b
  obtain ⟨Q,hQ,he⟩ := h b
  let E := (Fuchsian.poles P x.val)⁻¹ • evaluate Q x.val
  obtain ⟨a,ha,hv⟩ := H.free_velocity D b (E * framePart w)
  refine ⟨a,ha,(hf a).mpr ⟨Q,hQ,he.trans (velocity_eq_of_source D W ha).symm,?_⟩⟩
  change framePart (g a) = E * framePart w at hv
  rw [hv,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN),mul_one]
  exact (smul_inv_smul₀ ((poles_ne_zero _ _).mpr x.property) _).symm

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
