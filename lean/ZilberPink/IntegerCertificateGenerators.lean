import ZilberPink.IntegerCertificateEquivalence

/-!
# The Jacobian of any generating set gives the full tangent test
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

open Specialization
variable (w : Space d l) (v : Space d l)

def row (p : ZPoly d l) (j : Slots d l) :=
  ∑ k, MvPolynomial.pderiv k p * (Pi.single j 1 : Slots d l → ZPoly d l) (slot d l k)

def slope (p : ZPoly d l) : ℂ := ∑ j, val w (row p j) * v j

private theorem slope_add (p q : ZPoly d l) : slope w v (p+q) = slope w v p + slope w v q := by
  simp only [slope,row,map_add,add_mul,Finset.sum_add_distrib]

private theorem slope_mul (p q : ZPoly d l) (hq : val w q = 0) :
    slope w v (p*q) = val w p * slope w v q := by
  simp only [slope,row,MvPolynomial.pderiv_mul,map_sum,map_mul,map_add,hq,mul_zero,zero_add,
    mul_assoc,← Finset.mul_sum]

private def annihilator : Ideal (ZPoly d l) where
  carrier := {p | val w p = 0 ∧ slope w v p = 0}
  zero_mem' := by simp [slope,row]
  add_mem' := fun {p q} hp hq => by
    exact ⟨by rw [map_add,hp.1,hq.1,add_zero],by rw [slope_add,hp.2,hq.2,add_zero]⟩
  smul_mem' := fun p q hq => by
    change val w (p*q) = 0 ∧ slope w v (p*q) = 0
    rw [map_mul,slope_mul w v p q hq.1,hq.1,hq.2,mul_zero]
    exact ⟨rfl,rfl⟩

def generators (S : Finset (ZPoly d l)) : Matrix S (Slots d l) (ZPoly d l) := fun i => row i.val

theorem generators_ker (S : Finset (ZPoly d l)) (he : Ideal.span (S : Set _) = ideal w) :
    v ∈ ((generators S).map (val w)).mulVecLin.ker ↔ coefficientTuple v ∈ relationTangent (coefficientTuple w) := by
  constructor
  · intro h
    have hk : ideal w ≤ annihilator w v := by
      rw [← he,Ideal.span_le]
      intro p hp
      have ht : p ∈ ideal w := he ▸ Ideal.subset_span hp
      exact ⟨ht,congrFun h ⟨p,hp⟩⟩
    obtain ⟨g,hg,hh⟩ := finite_integer_equations (coefficientTuple w)
    apply (hh _).mpr
    apply (mem_jacobian_ker w (lift ∘ g) v).mp
    rw [← jacobian_eval]
    exact funext fun i => (hk (hg i)).2
  intro h
  change _ = 0
  funext i
  let g : ZRelations d l := fun _ => i.val
  have hv : v ∈ (jacobianMap w (lift ∘ g)).ker := by
    apply (mem_jacobian_ker w _ v).mpr
    intro j
    have ht : i.val ∈ ideal w := he ▸ Ideal.subset_span i.property
    exact (mem_relationTangent _ _).mp h _ (algebraic_lift _) ((eval_lift i.val _).trans ht)
  rw [← jacobian_eval] at hv
  let a := Fintype.equivFin (BareIndex d l) (.inl 0)
  exact congrFun hv a
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
