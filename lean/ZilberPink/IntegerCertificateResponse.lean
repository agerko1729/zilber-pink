import ZilberPink.IntegerCertificateSlots

/-!
# Integral polynomial matrices for the response and the differentiations of relations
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

namespace IntegerCertificate
open ArithmeticDerivation.IntegerRelations

def response (d : Fin r → ℤ) (l : ℕ) : Matrix (Output d l) (Slots d l) (ZPoly d l) :=
  fun i j => entry d l (velocity (scalarPart (indeterminates d l)) (matrixPart (indeterminates d l)) (Pi.single j 1)) 0 (.inl i)

def jacobian (g : ZRelations d l) : Matrix (Fin (size d l)) (Slots d l) (ZPoly d l) :=
  fun i j => ∑ k, MvPolynomial.pderiv k (g i) * (Pi.single j 1 : Slots d l → ZPoly d l) (slot d l k)

private theorem single (w : Space d l) (i : Slots d l) :
    val w ∘ (Pi.single i 1 : Slots d l → ZPoly d l) = Pi.single i 1 := by
  funext j
  simp [Pi.single_apply,apply_ite]

theorem response_eval (w : Space d P.card) :
    ((response d P.card).map (val w)).mulVecLin = unframedResponse P w := by
  have he : (response d P.card).map (val w) = LinearMap.toMatrix' (unframedResponse P w) := by
    ext i j
    change (val w ∘ entry d P.card (velocity (scalarPart (indeterminates d P.card)) (matrixPart (indeterminates d P.card))
      (Pi.single j 1)) 0) (.inl i) = _
    rw [map_entry,map_velocity,(parts w).1,(parts w).2,single,LinearMap.toMatrix'_apply]
    rfl
  rw [he]
  exact LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v

theorem jacobian_eval (w : Space d l) (g : ZRelations d l) :
    ((jacobian g).map (val w)).mulVecLin = jacobianMap w (lift ∘ g) := by
  have he : (jacobian g).map (val w) = LinearMap.toMatrix' (jacobianMap w (lift ∘ g)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (val w) (∑ k, MvPolynomial.pderiv k (g i) * (Pi.single j 1 : Slots d l → ZPoly d l) (slot d l k)) =
      ∑ k, MvPolynomial.eval (coefficientTuple w) (MvPolynomial.pderiv k (lift (g i))) *
        (Pi.single j 1 : Space d l) (slot d l k)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul,ArithmeticDerivation.IntegerRelations.lift,MvPolynomial.pderiv_map,MvPolynomial.eval_map]
    exact congrArg _ (congrFun (single w j) (slot d l k))
  rw [he]
  exact LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
