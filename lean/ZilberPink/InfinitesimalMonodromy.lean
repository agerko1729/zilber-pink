import ZilberPink.InfinitesimalQuotient
import ZilberPink.InfinitesimalResidual
import ZilberPink.FirstMonodromyActual

/-!
# Polynomial equations for the kernel of the framed monodromy differential
-/

/-!
## Integer polynomial equations uniform in the punctures and the marked point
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

/-- Coordinates of the ordered punctures, two coefficient vectors, the mark and the marked value. -/
inductive Index (d : Fin r → ℤ) (l : ℕ)
  | root : Fin l → Index d l
  | numerator : Columns d ((l:ℤ)-1) → Index d l
  | forcing : Columns d (2*(l:ℤ)-1) → Index d l
  | center : Index d l
  | mark : Fin r → Fin r → Index d l
  deriving Fintype, DecidableEq

abbrev Poly (d : Fin r → ℤ) (l : ℕ) := MvPolynomial (Index d l) ℤ

def delta (d : Fin r → ℤ) (l : ℕ) : Polynomial (Poly d l) :=
  ∏ k : Fin l, (Polynomial.X - Polynomial.C (MvPolynomial.X (.root k)))

def polynomials (d : Fin r → ℤ) (l : ℕ) :=
  let y : Index d l → Poly d l := MvPolynomial.X
  let H : Matrix (Fin r) (Fin r) (Poly d l) := fun i j => (delta d l).eval (y .center) * y (.mark i j)
  equations d l (delta d l) (build (y ∘ Index.numerator)) (build (y ∘ Index.forcing)) (y .center) H

def values (d : Fin r → ℤ) (u : Fin l → ℂ) (N M : PM r ℂ) (x : ℂ) (E : Mat r) : Index d l → ℂ
  | .root k => u k
  | .numerator k => coefficients d (l-1) N k
  | .forcing k => coefficients d (2*(l:ℤ)-1) M k
  | .center => x
  | .mark i j => E i j

/-- The equations have integer coefficients, independent of the
geometric fiber. Labeling all punctures without repetition suffices. -/
theorem framed_iff_polynomials {P : Finset ℂ} {N M : PM r ℂ} {x : ℂ} {E : Mat r}
    (u : Fin l → ℂ) (hi : Injective u) (hu : Finset.univ.image u = P) (hx : x ∉ P)
    (hs : NormalSplit P A d) (ha : Clears P 1 N A) (hb : Clears P 2 M B)
    (hn : Profile d ((l:ℤ)-1) N) (hq : Profile d (2*(l:ℤ)-1) M) :
    Framed P A B x E ↔ ∀ s i, MvPolynomial.eval₂ (Int.castRingHom ℂ) (values d u N M x E)
      (polynomials d l s i) = 0 := by
  let y : Index d l → Poly d l := MvPolynomial.X
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (values d u N M x E)
  have hv (j) : φ (y j) = values d u N M x E j := MvPolynomial.eval₂_X ..
  have hc : φ (y .center) = x := hv _
  have hcard : (P.card:ℤ) = l := by rw [← hu,Finset.card_image_of_injective _ hi,Finset.card_fin]
  have hD : (delta d l).map φ = polePolynomial P := by
    rw [delta,Polynomial.map_prod,polePolynomial,← hu,Finset.prod_image hi.injOn]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,show φ (MvPolynomial.X (.root k)) = u k from hv _]
  have ht : specialize φ (build (y ∘ Index.numerator)) = N := by
    rw [map_build,show φ ∘ y ∘ Index.numerator = coefficients d (l-1) N from funext fun i => hv _,hn.assemble_coefficients]
  have hk : specialize φ (build (y ∘ Index.forcing)) = M := by
    rw [map_build,show φ ∘ y ∘ Index.forcing = coefficients d (2*(l:ℤ)-1) M from funext fun i => hv _,hq.assemble_coefficients]
  let H : Matrix (Fin r) (Fin r) (Poly d l) := fun i j => (delta d l).eval (y .center) * y (.mark i j)
  have he : H.map φ = poles P (φ (y .center)) • E := by
    ext i j
    change φ ((delta d l).eval (y .center) * y (.mark i j)) = _
    rw [map_mul,← Polynomial.eval_map_apply φ,hD,eval_polePolynomial,hv (.mark i j)]
    rfl
  have h := framed_iff_equations φ _ _ _ _ _ hD (hc.symm ▸ hx) hcard he hs
    (ht.symm ▸ ha) (hk.symm ▸ hb) (ht.symm ▸ hn) (hk.symm ▸ hq)
  rw [hc] at h
  exact h

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

/-! ## The kernel of the differential -/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Family

open PlaneFlag
variable {P : Finset ℂ} {l : ℕ} {d : Fin r → ℤ} {m : ℤ} {a x : ℂ}

variable {u : ℂ → Scalar (l+1)} {v : ℂ → Columns d ((l:ℤ)-1) → ℂ}

open PathCover Equations
variable {L : ℂ → Mat r}

/-- The coordinate of the mark is held fixed. Punctures and bases
of the marked fiber can move. The splitting and spectral hypotheses
are imposed only on the central connection. -/
theorem monodromy_iff_polynomials (hu : RegularAt u a) (hv : RegularAt v a) (hD : poly (u a) = polePolynomial P)
    (hs : NormalSplit P (fun t => system u v (a,t)) d) (root : Fin l → ℂ) (hr : Injective root)
    (he : Finset.univ.image root = P) (x : punctured P) (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) :
    (∀ γ : Path x x, HasDerivAt (framedReturn (system u v) γ L) 0 a) ↔
      ∀ s i, MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (values d root (assemble d (l-1) (v a)) (differential u v a) x.val (deriv L a * (L a)⁻¹))
        (polynomials d l s i) = 0 :=
  (framed_iff_derivative (fun _ h => system_analytic hu hv hD h) hl hd x).symm.trans
    (framed_iff_polynomials root hr he x.property hs (system_clears hD) (differential_clears hu hv hD)
      (profile_assemble (v a)) (differential_profile u v a))

/-- This version permits equations with coefficients in any commutative
ring. The entries of the forcing numerator and the marked matrix
are linear in the parameter velocity. -/
theorem monodromy_iff_equations {K : Type} [CommRing K] (φ : K →+* ℂ)
    (D : Polynomial K) (N M : PM r K) (y : K) (H : Matrix (Fin r) (Fin r) K)
    (hu : RegularAt u a) (hv : RegularAt v a) (hD : poly (u a) = polePolynomial P)
    (hs : NormalSplit P (fun t => system u v (a,t)) d) (x : punctured P)
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) (hc : P.card = l)
    (h₁ : D.map φ = poly (u a)) (h₂ : specialize φ N = assemble d (l-1) (v a))
    (h₃ : specialize φ M = differential u v a) (h₄ : φ y = x.val)
    (h₅ : H.map φ = poles P x.val • (deriv L a * (L a)⁻¹)) :
    (∀ γ : Path x x, HasDerivAt (framedReturn (system u v) γ L) 0 a) ↔
      ∀ s i, φ (equations d l D N M y H s i) = 0 := by
  rw [← framed_iff_derivative (fun _ h => system_analytic hu hv hD h) hl hd x,← h₄]
  exact framed_iff_equations φ _ _ _ _ _ (h₁.trans hD) (h₄.symm ▸ x.property) (by rw [hc]) (h₄.symm ▸ h₅) hs
    (h₂.symm ▸ system_clears hD) (h₃.symm ▸ differential_clears hu hv hD)
    (h₂.symm ▸ profile_assemble (v a)) (h₃.symm ▸ differential_profile u v a)

end Family

end Infinitesimal
end
end ZilberPink.Fuchsian
