import ZilberPink.InfinitesimalBaseChange

/-!
# Equations over the coefficient ring for the marked solvability locus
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

variable {I J : Type} [Fintype J] [DecidableEq J]

def residual (L : Matrix I J K) (y : I → K) (s : J → I) : I → K :=
  (L.submatrix s id).det • y - L.mulVec ((L.submatrix s id).adjugate.mulVec (y ∘ s))

theorem map_residual (L : Matrix I J K) (y : I → K) (s : J → I) :
    φ ∘ residual L y s = residual (L.map φ) (φ ∘ y) s := by
  let T := L.submatrix s id
  have ht : φ.mapMatrix T = (L.map φ).submatrix s id := rfl
  have hi : φ ∘ T.adjugate.mulVec (y ∘ s) = (φ.mapMatrix T).adjugate.mulVec ((φ ∘ y) ∘ s) := by
    rw [← φ.map_adjugate]
    exact funext fun i => φ.map_mulVec T.adjugate (y ∘ s) i
  funext i
  change φ (T.det * y i - L.mulVec (T.adjugate.mulVec (y ∘ s)) i) = _
  rw [map_sub,map_mul,φ.map_det,φ.map_mulVec,hi,ht]
  rfl

theorem zero_iff (L : Matrix I J K) (y : I → K) :
    ResidualZero (L.map φ) (φ ∘ y) ↔ ∀ s i, φ (residual L y s i) = 0 := by
  constructor
  · intro h s i
    change (φ ∘ residual L y s) i = 0
    rw [map_residual,residual,h s,sub_self,Pi.zero_apply]
  intro h s
  apply sub_eq_zero.mp
  change residual (L.map φ) (φ ∘ y) s = 0
  rw [← map_residual]
  exact funext (h s)

def equations (d : Fin r → ℤ) (m : ℤ) (D : Polynomial K) (N M : PM r K) (x : K)
    (H : Matrix (Fin r) (Fin r) K) :=
  residual (matrix d m D N x) (entry d m M H)

theorem framed_iff_equations (D : Polynomial K) (N M : PM r K) (x : K) (H : Matrix (Fin r) (Fin r) K)
    {P : Finset ℂ} {E : Mat r} (hD : D.map φ = polePolynomial P)
    (hx : φ x ∉ P) (hm : (P.card:ℤ) = m) (he : H.map φ = poles P (φ x) • E)
    (hs : NormalSplit P A d) (ha : Clears P 1 (specialize φ N) A) (hb : Clears P 2 (specialize φ M) B)
    (hn : Profile d (m-1) (specialize φ N)) (hq : Profile d (2*m-1) (specialize φ M)) :
    Framed P A B (φ x) E ↔ ∀ s i, φ (equations d m D N M x H s i) = 0 := by
  subst m
  rw [framed_iff_residual hx hs ha hb hn hq,response,← he,← map_entry,← map_matrix φ D N x hD]
  exact zero_iff φ _ _

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
