import ZilberPink.GaugeFamilyEnlarge
import ZilberPink.GaugeFamilyReturn

/-!
# Transfer of the entire horizontal comparison by polynomial equations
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

namespace GaugeFamily

variable {g k : ℕ} {s t : Vec k}

variable {W : Slots d l → Ring k} {Z T : FamilyMatrix k r} {b : ℕ}

def coeff (W : Slots d l → Ring k) (t : Vec k) (z : ℂ) := system d l (basis W t,z)

theorem transfer_gauge (ht : Specialization.Specializes s t)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hd : scalarPart (basis W s) = polePolynomial P)
    (hQ : ∀ i j a, IsAlgebraic ℚ ((atBase Z s i j).coeff a)) (hb : Clears P b (atBase Z s) B)
    (he : Horizontal P (coeff W s) B (overPoles P e (atBase T s))) :
    scalarPart (basis W t) = polePolynomial P ∧
      Horizontal P (coeff W t) B (overPoles P e (atBase T t)) := by
  let D := scalarPart W
  have hd₀ : D.map (Specialization.value s) = polePolynomial P := (scalar_basis W s).trans hd
  have hdt : D.map (Specialization.value t) = polePolynomial P :=
    (fixed_poly ht D (by rw [hd₀];exact algebraic_polePolynomial hp)).trans hd₀
  have hd' := (scalar_basis W t).symm.trans hdt
  let X := gaugeOp (D^1) (D^b) (D^e) (matrixPart W) Z T
  have hf (z : Vec k) (hz : D.map (Specialization.value z) = polePolynomial P) :
      atBase X z = gaugeOp (polePolynomial P ^ 1) (polePolynomial P ^ b) (polePolynomial P ^ e)
        (matrixPart (basis W z)) (atBase Z z) (atBase T z) := by
    rw [atBase,show X = gaugeOp (D^1) (D^b) (D^e) (matrixPart W) Z T from rfl,spec_gauge,
      Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,hz,← matrix_basis W z]
    rfl
  have h₀ : atBase X s = 0 := by
    rw [hf s hd₀]
    exact (gauge_iff (central_clears _ hd) hb (clears_overPoles P e _)).mp he
  have hx : atBase X t = 0 := Matrix.ext fun i j =>
    spec_zero (φ := Specialization.value s) (ψ := Specialization.value t) ht (congrArg (fun Y : PolMat r => Y i j) h₀)
  rw [hf t hdt,fixed_matrix ht Z hQ] at hx
  exact ⟨hd',(gauge_iff (central_clears _ hd') hb (clears_overPoles P e _)).mpr hx⟩

end GaugeFamily

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
