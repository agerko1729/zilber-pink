import ZilberPink.InfinitesimalDirections
import ZilberPink.FirstMonodromyActual

/-!
# Algebraic linear equations for stationary monodromy directions in a split family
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

variable {T : Type} [Fintype T]
    (D : Polynomial K) (N : PM r K) (y : K) (M : T → PM r K) (H : T → Matrix (Fin r) (Fin r) K)
    {P : Finset ℂ} {x : ℂ} {E : Mat r} {v : T → ℂ} {G : PM r ℂ}

theorem framed_iff_direction (hD : D.map φ = polePolynomial P)
    (hx : x ∉ P) (hy : φ y = x) (hm : (P.card:ℤ) = m)
    (hs : NormalSplit P A d) (ha : Clears P 1 (specialize φ N) A) (hb : Clears P 2 G B)
    (hn : Profile d (m-1) (specialize φ N)) (hq : Profile d (2*m-1) G)
    (hM : ∑ k, v k • specialize φ (M k) = G) (hH : ∑ k, v k • (H k).map φ = poles P x • E) :
    Framed P A B x E ↔ ((directions d m D N y M H).map φ).mulVec v = 0 := by
  subst m
  have hi (s : Columns d P.card → Rows d P.card) (i : Rows d P.card) :
      ((directions d P.card D N y M H).map φ).mulVec v (s,i) =
        residual (testMatrix P d (specialize φ N) x) (response P d G x E) s i := by
    rw [directions_apply,hM,hH,map_matrix φ _ _ _ hD,hy,response]
  rw [framed_iff_residual hx hs ha hb hn hq]
  constructor
  · intro h
    funext ⟨s,i⟩
    rw [hi,residual,h s,sub_self,Pi.zero_apply,Pi.zero_apply]
  intro h s
  apply sub_eq_zero.mp
  funext i
  exact (hi s i).symm.trans (congrFun h (s,i))

open PathCover

/-- The matrix is defined over the ring of the presentations. It
does not depend on the parameter direction v or the loop. -/
theorem monodromy_iff_kernel {W : ℂ × ℂ → Mat r} {a : ℂ} {L : ℂ → Mat r}
    (x : punctured P) (hy : φ y = x.val) (hm : (P.card:ℤ) = m) (hD : D.map φ = polePolynomial P)
    (hw : ∀ z ∉ P, AnalyticAt ℂ W (a,z)) (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0)
    (hs : NormalSplit P (fun z => W (a,z)) d) (ha : Clears P 1 (specialize φ N) (fun z => W (a,z)))
    (hb : Clears P 2 G (parameterDerivative W a)) (hn : Profile d (m-1) (specialize φ N)) (hq : Profile d (2*m-1) G)
    (hM : ∑ k, v k • specialize φ (M k) = G)
    (hH : ∑ k, v k • (H k).map φ = poles P x.val • (deriv L a * (L a)⁻¹)) :
    (∀ γ : Path x x, HasDerivAt (framedReturn W γ L) 0 a) ↔
      v ∈ ((directions d m D N y M H).map φ).mulVecLin.ker :=
  (framed_iff_derivative hw hl hd x).symm.trans
    (framed_iff_direction φ D N y M H hD x.property hy hm hs ha hb hn hq hM hH)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
