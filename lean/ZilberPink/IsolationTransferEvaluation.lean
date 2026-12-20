import ZilberPink.IsolationTransferOrigin

/-!
# Variation of a rational comparison at the fixed ordinary point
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
namespace IsolationTransfer
variable {f : Fin r → ℤ} {i k m : ℕ} {D : Finset ℂ}

variable {Y : Slots f i → Ring m} {s : Fin l → Fin h} {u : Fin i → Fin m}
    {z : Vec (m+r*r)} {T : PolMat r}

variable (Y : Slots f i → Ring k) (U : FamilyMatrix k r) (e : ℕ) (a : Vec k)

def read (w : ℂ) := (((scalarPart (basis Y a)).eval w)^e)⁻¹ • evaluate (atBase U a) w

theorem read_eq (he : scalarPart (basis Y a) = polePolynomial P) : read Y U e a = overPoles P e (atBase U a) := by
  funext w
  rw [read,he,eval_polePolynomial]
  rfl

theorem continuous_read (he : scalarPart (basis Y a) = polePolynomial P) (x : punctured P) :
    ContinuousAt (fun y => read Y U e y x.val) a := by
  have ht : Continuous (fun t => (scalarPart (basis Y t)).eval x.val) := by
    simp only [← scalar_basis]
    exact continuous_poly _ _
  have hn : (scalarPart (basis Y a)).eval x.val ≠ 0 := by
    rw [he,eval_polePolynomial];exact (poles_ne_zero _ _).mpr x.property
  have hc : Continuous (fun t => evaluate (atBase U t) x.val) :=
    continuous_pi fun i => continuous_pi fun j => continuous_poly (U i j) _
  exact ((ht.continuousAt.pow e).inv₀ (pow_ne_zero _ hn)).smul hc.continuousAt

theorem coeff_embed (π : Fin (h+r*r) → Fin k) (W : Slots d l → Ring h) :
    coeff (embed π W) a = coeff W (base h r (a ∘ π)) := by
  funext t
  rw [coeff,basis_embed,coeff]

end IsolationTransfer

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
