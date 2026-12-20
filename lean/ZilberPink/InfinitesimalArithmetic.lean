import ZilberPink.InfinitesimalTransport

/-!
# The marked first-order solution over the algebraic numbers
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PlaneFlag
variable {P : Finset ℂ} {d : Fin r → ℤ} {N M Q R : PolMat r} {t : ℂ}

open FilteredLine (mapPol)
variable {x : ℂ} {E : Mat r}

def AlgebraicMatrix (N : PolMat r) := ∀ i j k, IsAlgebraic ℚ ((N i j).coeff k)

theorem AlgebraicMatrix.fixed (h : AlgebraicMatrix N) (σ : ArithmeticAut) : mapPol σ N = N := by
  ext i j k
  rw [mapPol,Polynomial.coeff_map]
  exact σ.fix (h i j k)

theorem image_fixed (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) : P.image σ = P := by
  ext t
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [σ.fix (hp v hv)]
    exact hv
  exact fun ht => ⟨t,ht,σ.fix (hp t ht)⟩

theorem Witness.algebraic (h : Witness P d N M x E Q) (hx : x ∉ P)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hn : AlgebraicMatrix N) (hm : AlgebraicMatrix M)
    (ht : IsAlgebraic ℚ x) (he : ∀ i j, IsAlgebraic ℚ (E i j)) : AlgebraicMatrix Q := by
  intro i j k
  apply algebraic_of_finite_orbit
  apply (finite_singleton ((Q i j).coeff k)).subset
  rintro _ ⟨σ,rfl⟩
  have hu := h.fixed σ hx (image_fixed hp σ) (hn.fixed σ) (hm.fixed σ) (σ.fix ht) (Matrix.ext fun u v => σ.fix (he u v))
  have hs := congrArg (fun T : PolMat r => (T i j).coeff k) hu
  change ((Q i j).map σ.toRingHom).coeff k = (Q i j).coeff k at hs
  rw [Polynomial.coeff_map] at hs
  exact hs

theorem framed_iff_algebraic (hx : x ∉ P) (hs : NormalSplit P A d) (ha : Clears P 1 N A)
    (hb : Clears P 2 M B) (hd : Profile d (2*(P.card:ℤ)-1) M)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hn : AlgebraicMatrix N) (hm : AlgebraicMatrix M)
    (ht : IsAlgebraic ℚ x) (he : ∀ i j, IsAlgebraic ℚ (E i j)) :
    Framed P A B x E ↔ ∃! Q, Witness P d N M x E Q ∧ AlgebraicMatrix Q := by
  rw [framed_iff hx hs ha hb hd]
  constructor
  · rintro ⟨Q,h⟩
    exact ⟨Q,⟨h,h.algebraic hx hp hn hm ht he⟩,fun _ k => k.1.unique h hx⟩
  rintro ⟨Q,⟨h,_⟩,_⟩
  exact ⟨Q,h⟩

end Infinitesimal
end
end ZilberPink.Fuchsian
