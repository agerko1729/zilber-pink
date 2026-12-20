import ZilberPink.FilteredPolynomialFamily
import ZilberPink.FreeMarkingPacket

/-!
# Coordinates of two polynomial matrices and arbitrary additional parameters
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

variable {b k : ℕ} {W : Space d l} {U : Fin l → ℂ} {Q B : PolMat r} {y : Vec k} {L : Mat r}

abbrev Entry (r b : ℕ) := Columns (0 : Fin r → ℤ) b
abbrev Indices (r b k : ℕ) := Entry r b ⊕ Entry r b ⊕ Fin k
abbrev count (r b k : ℕ) := Fintype.card (Indices r b k)
abbrev size (d : Fin r → ℤ) (l b k : ℕ) := Fintype.card (Packet d l (count r b k))

def extra (b : ℕ) (Q B : PolMat r) (y : Vec k) : Vec (count r b k) :=
  Sum.elim (coefficients 0 b Q) (Sum.elim (coefficients 0 b B) y) ∘ (Fintype.equivFin _).symm

def allData (W : Space d l) (U : Fin l → ℂ) (b : ℕ) (Q B : PolMat r) (y : Vec k) :=
  payload W U (extra b Q B y)

def primary (d : Fin r → ℤ) (l b k : ℕ) (i : Slots d l) : Ring (size d l b k) :=
  MvPolynomial.X (Fintype.equivFin (Packet d l (count r b k)) (.inl i))

theorem basis_primary (d : Fin r → ℤ) (l b k : ℕ) :
    basis (primary d l b k) = payloadSystem d l (count r b k) := by
  funext t i
  exact MvPolynomial.eval₂_X ..

def entryIdx (d : Fin r → ℤ) (l b k : ℕ) (i : Indices r b k) : Fin (size d l b k) :=
  Fintype.equivFin (Packet d l (count r b k)) (.inr (.inr (Fintype.equivFin _ i)))

def universalQ (d : Fin r → ℤ) (l b k : ℕ) : FamilyMatrix (size d l b k) r :=
  build (d := 0) (m := b) fun i => MvPolynomial.X (entryIdx d l b k (.inl i))

def universalB (d : Fin r → ℤ) (l b k : ℕ) : FamilyMatrix (size d l b k) r :=
  build (d := 0) (m := b) fun i => MvPolynomial.X (entryIdx d l b k (.inr (.inl i)))

theorem read_extra (i : Indices r b k) : allData W U b Q B y (entryIdx d l b k i) =
    Sum.elim (coefficients 0 b Q) (Sum.elim (coefficients 0 b B) y) i := by
  simp only [allData,payload,assemblePacket,entryIdx,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,extra]

theorem read_Q (hQ : Profile 0 b Q) : atBase (universalQ d l b k) (allData W U b Q B y) = Q := by
  rw [atBase,universalQ,map_build]
  refine Eq.trans ?_ hQ.assemble_coefficients
  congr 1
  funext i
  exact (MvPolynomial.eval₂_X ..).trans (read_extra (.inl i))

theorem read_B (hB : Profile 0 b B) : atBase (universalB d l b k) (allData W U b Q B y) = B := by
  rw [atBase,universalB,map_build]
  refine Eq.trans ?_ hB.assemble_coefficients
  congr 1
  funext i
  exact (MvPolynomial.eval₂_X ..).trans (read_extra (.inr (.inl i)))

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
