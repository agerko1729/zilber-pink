import ZilberPink.InfinitesimalDirections
import ZilberPink.InfinitesimalQuotient

/-!
# Coordinates on the space of split systems with a frame at a marked point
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

abbrev Slots (d : Fin r → ℤ) (l : ℕ) := Fin (l+1) ⊕ Columns d ((l:ℤ)-1) ⊕ (Fin r × Fin r)

def scalarPart (v : Slots d l → K) : Polynomial K :=
  ∑ i : Fin (l+1), Polynomial.monomial i.val (v (.inl i))

def matrixPart (v : Slots d l → K) : PM r K := build (fun j => v (.inr (.inl j)))

def framePart (v : Slots d l → K) : Matrix (Fin r) (Fin r) K := fun i j => v (.inr (.inr (i,j)))

def velocity (D : Polynomial K) (N : PM r K) (v : Slots d l → K) :=
  D • matrixPart v - scalarPart v • N

def initial (D : Polynomial K) (x : K) (U : Matrix (Fin r) (Fin r) K) (v : Slots d l → K) :=
  D.eval x • (framePart v * U)

theorem map_scalarPart (v : Slots d l → K) : (scalarPart v).map φ = scalarPart (φ ∘ v) := by
  simp only [scalarPart,Polynomial.map_sum,Polynomial.map_monomial,Function.comp_apply]

theorem map_matrixPart (v : Slots d l → K) : specialize φ (matrixPart v) = matrixPart (φ ∘ v) :=
  map_build φ _

theorem map_velocity (D : Polynomial K) (N : PM r K) (v : Slots d l → K) :
    specialize φ (velocity D N v) = velocity (D.map φ) (specialize φ N) (φ ∘ v) := by
  have hs (p : Polynomial K) (Q : PM r K) : specialize φ (p • Q) = p.map φ • specialize φ Q :=
    Matrix.ext fun _ _ => Polynomial.map_mul φ
  rw [velocity,map_sub,hs,hs,map_matrixPart,map_scalarPart,velocity]

theorem map_initial (D : Polynomial K) (x : K) (U : Matrix (Fin r) (Fin r) K) (v : Slots d l → K) :
    (initial D x U v).map φ = initial (D.map φ) (φ x) (U.map φ) (φ ∘ v) := by
  have he : φ.mapMatrix (framePart v * U) = framePart (φ ∘ v) * U.map φ := map_mul φ.mapMatrix _ _
  ext i j
  change φ (D.eval x * (framePart v * U) i j) = (D.map φ).eval (φ x) * (framePart (φ ∘ v) * U.map φ) i j
  rw [map_mul,Polynomial.eval_map_apply,← he]
  rfl

def chart (d : Fin r → ℤ) (l : ℕ) (D : Polynomial K) (N : PM r K) (x : K) (U : Matrix (Fin r) (Fin r) K) :
    Matrix (Tests d l) (Slots d l) K :=
  directions d l D N x (fun k => velocity D N (Pi.single k 1)) (fun k => initial D x U (Pi.single k 1))

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
