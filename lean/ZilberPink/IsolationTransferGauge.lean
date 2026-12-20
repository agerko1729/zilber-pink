import ZilberPink.RigidDataGauge
import ZilberPink.MotionSpectrumEquation

/-!
# Polynomial transport between two moving regular singular presentations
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

variable {a b : Vec k} {X : Slots d l → Ring k} {Y : Slots f i → Ring k} {T : FamilyMatrix k r}

theorem same_poly (h : Specialization.Specializes a b) (A B : Polynomial (Ring k))
    (he : A.map (Specialization.value a) = B.map (Specialization.value a)) :
    A.map (Specialization.value b) = B.map (Specialization.value b) := by
  have hs : Equations.Specializes (Specialization.value a) (Specialization.value b) := h
  ext j
  rw [Polynomial.coeff_map,Polynomial.coeff_map]
  apply hs.eq
  simpa only [Polynomial.coeff_map] using congrArg (fun p : Polynomial ℂ => p.coeff j) he

theorem transport (hs : Specialization.Specializes a b)
    (ha : scalarPart (basis X a) = polePolynomial P) (hb : scalarPart (basis Y a) = polePolynomial P)
    (hd : scalarPart (basis Y b) = polePolynomial D)
    (he : Horizontal P (coeff X a) (coeff Y a) (overPoles P e (atBase T a))) :
    Horizontal D (coeff X b) (coeff Y b) (overPoles D e (atBase T b)) := by
  let U := scalarPart Y
  have ht : scalarPart (basis X b) = polePolynomial D := by
    have hh := same_poly hs (scalarPart X) U (by rw [scalar_basis,show U = scalarPart Y from rfl,scalar_basis,ha,hb])
    exact (scalar_basis X b).symm.trans (hh.trans ((scalar_basis Y b).trans hd))
  let C := gaugeOp (U^1) (U^1) (U^e) (matrixPart X) (matrixPart Y) T
  have hc (z : Vec k) (P' : Finset ℂ) (hz : scalarPart (basis Y z) = polePolynomial P') :
      atBase C z = gaugeOp (polePolynomial P' ^ 1) (polePolynomial P' ^ 1) (polePolynomial P' ^ e)
        (matrixPart (basis X z)) (matrixPart (basis Y z)) (atBase T z) := by
    unfold C U
    rw [atBase,spec_gauge,Polynomial.map_pow,Polynomial.map_pow,scalar_basis,hz,← matrix_basis X z,← matrix_basis Y z]
    rfl
  have h₀ : atBase C a = 0 := by
    rw [hc a P hb]
    exact (gauge_iff (central_clears _ ha) (central_clears _ hb) (clears_overPoles P e _)).mp he
  have hh : atBase C b = 0 := Matrix.ext fun i j =>
    spec_zero (φ:=Specialization.value a) (ψ:=Specialization.value b) hs (congrArg (fun M : PolMat r => M i j) h₀)
  rw [hc b D hd] at hh
  exact (gauge_iff (central_clears _ ht) (central_clears _ hd) (clears_overPoles D e _)).mpr hh

end IsolationTransfer

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
