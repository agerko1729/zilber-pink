import ZilberPink.ABGOrbit
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The integral polynomial quotient of a dyadic matrix group

Realize the quotient as functions on the supplied group.
A separate density condition identifies this quotient with
restriction to a larger algebraic locus.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open MvPolynomial
noncomputable section

local notation "R" => ℤ_[2]
variable {Γ : Type} [Group Γ] {r : ℕ}
local notation "I" => Fin r × Fin r
local notation "M" => Matrix (Fin r) (Fin r) R
variable (τ : Γ →* Matrix (Fin r) (Fin r) R) (d : ℕ)

def coordinates {K : Type} (B : Matrix (Fin r) (Fin r) K) : I → K := fun i => B i.1 i.2

def restriction : restrictTotalDegree I R d →ₗ[R] (Γ → R) :=
  (LinearMap.pi fun g => (aeval (coordinates (τ g))).toLinearMap).comp (restrictTotalDegree I R d).subtype

def lattice : Submodule R (Γ → R) := (restriction τ d).range

instance lattice_finite : Module.Finite R (lattice τ d) := by
  unfold lattice
  infer_instance

instance lattice_free : Module.Free R (lattice τ d) := by
  apply Module.free_of_finite_type_torsion_free'

private def substitute (B : M) (i : I) : MvPolynomial I R :=
  ∑ j, X (i.1,j) * C (B j i.2)

private theorem degree_substitute (B : M) (i : I) : (substitute B i).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X,totalDegree_C]

private theorem degree_translation (B : M) (p : MvPolynomial I R) :
    (aeval (substitute B) p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq,totalDegree_C,zero_add,Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (degree_substitute B i))

private theorem eval_translation (A B : M) (p : MvPolynomial I R) :
    eval (coordinates A) (aeval (substitute B) p) = eval (coordinates (A*B)) p := by
  change aeval _ (bind₁ _ p) = aeval (coordinates (A*B)) p
  rw [aeval_bind₁]
  have he : (fun i => aeval (coordinates A) (substitute B i)) = coordinates (A*B) := by
    ext i
    simp only [substitute,map_sum,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,coordinates,Matrix.mul_apply]
  rw [he]

theorem right_mem (g : Γ) (x : lattice τ d) : (fun h => x.val (h*g)) ∈ lattice τ d := by
  obtain ⟨p,hp⟩ := x.property
  let q := aeval (substitute (τ g)) p.val
  have hq : q.totalDegree ≤ d := (degree_translation _ _).trans ((mem_restrictTotalDegree _ _ _).mp p.property)
  refine ⟨⟨q,(mem_restrictTotalDegree _ _ _).mpr hq⟩,funext fun h => ?_⟩
  change eval (coordinates (τ h)) q = x.val (h*g)
  rw [← hp]
  change eval (coordinates (τ h)) q = eval (coordinates (τ (h*g))) p.val
  rw [map_mul]
  exact eval_translation _ _ _

def right (g : Γ) : lattice τ d →ₗ[R] lattice τ d where
  toFun x := ⟨fun h => x.val (h*g),right_mem τ d g x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def translation : Γ →* (lattice τ d ≃ₗ[R] lattice τ d) where
  toFun g := { right τ d g with
    invFun := right τ d g⁻¹
    left_inv := fun x => Subtype.ext (funext fun h => congrArg x.val (inv_mul_cancel_right h g))
    right_inv := fun x => Subtype.ext (funext fun h => congrArg x.val (mul_inv_cancel_right h g)) }
  map_one' := LinearEquiv.ext fun x => Subtype.ext (funext fun h => congrArg x.val (mul_one h))
  map_mul' g h := LinearEquiv.ext fun x => Subtype.ext (funext fun t => congrArg x.val (mul_assoc t g h).symm)

def action : Action Γ (lattice τ d) := ⟨translation τ d,(LinearMap.proj 1).comp (lattice τ d).subtype⟩

theorem row_eq (g : Γ) (p : lattice τ d) : (action τ d).row g p = p.val g := by
  change p.val (1*g) = p.val g
  rw [one_mul]

theorem separates : (action τ d).Separates := by
  intro x hx
  exact Subtype.ext (funext fun g => (row_eq τ d g x).symm.trans (hx g))

theorem exists_translates : Nonempty (action τ d).Translates := (action τ d).exists_translates (separates τ d)

end
end ZilberPink.DyadicOrbit.MatrixRows
