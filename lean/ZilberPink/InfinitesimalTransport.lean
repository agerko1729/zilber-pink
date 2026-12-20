import ZilberPink.InfinitesimalFramed

/-!
# Transport of the finite linear test under field automorphisms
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
variable (σ : ArithmeticAut)

theorem move_poles (P : Finset ℂ) :
    (polePolynomial P).map σ.toRingHom = polePolynomial (P.image σ) := by
  rw [polePolynomial,polePolynomial,Finset.prod_image σ.injective.injOn]
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl

theorem move_scalar (P : Finset ℂ) (t : ℂ) : σ (poles P t) = poles (P.image σ) (σ t) := by
  rw [← eval_polePolynomial,← eval_polePolynomial,← move_poles]
  exact (Polynomial.eval_map_apply σ.toRingHom _).symm

theorem move_operator (P : Finset ℂ) (N Q : PolMat r) :
    operator (P.image σ) (mapPol σ N) (mapPol σ Q) = mapPol σ (operator P N Q) := by
  let ψ := (Polynomial.mapRingHom σ.toRingHom).mapMatrix (m := Fin r)
  have he (F : PolMat r) : mapPol σ F = ψ F := rfl
  have hs (q : Polynomial ℂ) (T : PolMat r) : ψ (q • T) = q.map σ.toRingHom • ψ T :=
    Matrix.ext fun i j => Polynomial.map_mul σ.toRingHom
  have hd : derivative (ψ Q) = ψ (derivative Q) :=
    Matrix.ext fun i j => Polynomial.derivative_map _ _
  simp only [he,operator,map_sub,map_mul,hs,← move_poles,hd,Polynomial.derivative_map]

variable {x : ℂ} {E : Mat r}

theorem Witness.move (h : Witness P d N M x E Q) :
    Witness (P.image σ) d (mapPol σ N) (mapPol σ M) (σ x) (E.map σ) (mapPol σ Q) := by
  refine ⟨?_,by rw [move_operator,h.2.1],?_⟩
  · intro i j hn
    rw [mapPol,Polynomial.natDegree_map,Finset.card_image_of_injective _ σ.injective]
    exact h.1 i j fun hz => hn (by rw [mapPol,hz,Polynomial.map_zero])
  rw [FilteredLine.eval_mapPol,conjugate_apply,h.2.2,← move_scalar σ]
  exact Matrix.ext fun _ _ => map_mul σ _ _

theorem Witness.fixed (h : Witness P d N M x E Q) (hx : x ∉ P)
    (hp : P.image σ = P) (hn : mapPol σ N = N) (hm : mapPol σ M = M)
    (ht : σ x = x) (he : E.map σ = E) : mapPol σ Q = Q := by
  have k := h.move σ
  rw [hp,hn,hm,ht,he] at k
  exact k.unique h hx

end Infinitesimal
end
end ZilberPink.Fuchsian
