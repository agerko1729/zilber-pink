import ZilberPink.InfinitesimalElimination

/-!
# Base change for the polynomial infinitesimal operator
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

abbrev PM (r : ℕ) (K : Type) [CommRing K] := Matrix (Fin r) (Fin r) (Polynomial K)
abbrev specialize (φ : K →+* ℂ) := (Polynomial.mapRingHom φ).mapMatrix (m := Fin r)

def build (u : Columns d m → K) : PM r K :=
  fun i j => ∑ k : Fin ((m+d i-d j+1).toNat), Polynomial.monomial k.val (u ⟨i,j,k⟩)

theorem map_build (u : Columns d m → K) : specialize φ (build u) = assemble d m (φ ∘ u) := by
  apply Matrix.ext
  intro i j
  change (build u i j).map φ = _
  simp only [build,Polynomial.map_sum,Polynomial.map_monomial,assemble_entry,Function.comp_apply]

def op (D : Polynomial K) (N Q : PM r K) : PM r K :=
  D • Q.map Polynomial.derivative - D.derivative • Q - (N * Q - Q * N)

theorem map_op (D : Polynomial K) (N Q : PM r K) {P : Finset ℂ} (hD : D.map φ = polePolynomial P) :
    specialize φ (op D N Q) = operator P (specialize φ N) (specialize φ Q) := by
  have hs (p : Polynomial K) (T : PM r K) : specialize φ (p • T) = p.map φ • specialize φ T :=
    Matrix.ext fun _ _ => Polynomial.map_mul φ
  have hd : specialize φ (Q.map Polynomial.derivative) = PlaneFlag.derivative (specialize φ Q) :=
    Matrix.ext fun _ _ => (Polynomial.derivative_map _ _).symm
  simp only [op,operator,map_sub,map_mul,hs,hd,← Polynomial.derivative_map,hD]

def entry (d : Fin r → ℤ) (m : ℤ) (Q : PM r K) (E : Matrix (Fin r) (Fin r) K) : Rows d m → K :=
  Sum.elim (fun s => (Q s.1 s.2.1).coeff s.2.2.val) fun s => E s.1 s.2

theorem map_entry (Q : PM r K) (E : Matrix (Fin r) (Fin r) K) :
    φ ∘ entry d m Q E = record d m (specialize φ Q) (E.map φ) := by
  funext t
  cases t with
  | inl s => exact (Polynomial.coeff_map ..).symm
  | inr s => rfl

theorem map_value (Q : PM r K) (x : K) :
    (Q.map (Polynomial.evalRingHom x)).map φ = PlaneFlag.evaluate (specialize φ Q) (φ x) :=
  Matrix.ext fun _ _ => (Polynomial.eval_map_apply φ _).symm

def matrix (d : Fin r → ℤ) (m : ℤ) (D : Polynomial K) (N : PM r K) (x : K) :
    Matrix (Rows d m) (Columns d m) K := fun t c =>
  let Q := build (Pi.single c 1)
  entry d m (op D N Q) (Q.map (Polynomial.evalRingHom x)) t

theorem map_matrix (D : Polynomial K) (N : PM r K) (x : K) {P : Finset ℂ} (hD : D.map φ = polePolynomial P) :
    (matrix d P.card D N x).map φ = testMatrix P d (specialize φ N) (φ x) := by
  apply Matrix.ext
  intro t c
  let u : Columns d P.card → K := Pi.single c 1
  have hu : φ ∘ u = Pi.single c 1 := by
    funext k
    simp [u,Pi.single_apply,apply_ite]
  change (φ ∘ entry d P.card (op D N (build u)) ((build u).map (Polynomial.evalRingHom x))) t = _
  rw [map_entry,map_value,map_op φ _ _ _ hD,map_build,hu,testMatrix,LinearMap.toMatrix'_apply]
  rfl

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
