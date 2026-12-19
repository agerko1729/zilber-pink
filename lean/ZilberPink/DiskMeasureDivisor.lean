import ZilberPink.DiskMomentsEffective
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Orders at infinity and at prime polynomials
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FunctionField

variable {n : ℕ}

open UniqueFactorizationMonoid
local instance : NormalizationMonoid (ZPoly n) := UniqueFactorizationMonoid.normalizationMonoid

abbrev Divisor (n : ℕ) := ℤ × (ZPoly n →₀ ℤ)

def divisor (p : ZPoly n) : Divisor n :=
  (-(p.totalDegree:ℤ),(factorization p).mapRange Int.ofNat rfl)

def place : Option (ZPoly n) → Divisor n →+ ℤ
  | none => AddMonoidHom.fst _ _
  | some p => { toFun := fun D => D.2 p, map_zero' := rfl, map_add' := fun _ _ => rfl }

@[simp] theorem divisor_one : divisor (1:ZPoly n) = 0 := by ext <;> simp [divisor]

theorem divisor_mul {p q : ZPoly n} (hp : p ≠ 0) (hq : q ≠ 0) : divisor (p*q) = divisor p + divisor q := by
  ext
  · simp [divisor,MvPolynomial.totalDegree_mul_of_isDomain hp hq,add_comm]
  simp [divisor,factorization_mul hp hq]

theorem divisor_irreducible {p : ZPoly n} (hp : Irreducible p) :
    ∃ q : ZPoly n, Associated p q ∧ (divisor p).2 = Finsupp.single q 1 := by
  refine ⟨normalize p,associated_normalize p,?_⟩
  ext t
  simp [divisor,factorization,normalizedFactors_irreducible hp,Finsupp.single_apply]

theorem divisor_unit {p : ZPoly n} (hp : IsUnit p) : divisor p = 0 := by
  have hd := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hp).2
  ext <;> simp [divisor,hd,factorization,normalizedFactors_of_isUnit hp]

private theorem count_add {p q : ZPoly n} (hp : p ≠ 0) (hq : q ≠ 0) (hs : p+q ≠ 0) (v : ZPoly n) :
    min (factorization p v) (factorization q v) ≤ factorization (p+q) v := by
  by_cases h : factorization p v = 0
  · simp [h]
  have hv : v ∈ normalizedFactors p := by
    simpa only [support_factorization,Multiset.mem_toFinset] using Finsupp.mem_support_iff.mpr h
  have hi := irreducible_of_normalized_factor v hv
  have hn := normalize_normalized_factor v hv
  have hh := min_le_emultiplicity_add (p:=v) (a:=p) (b:=q)
  rw [emultiplicity_eq_count_normalizedFactors hi hp, emultiplicity_eq_count_normalizedFactors hi hq,
    emultiplicity_eq_count_normalizedFactors hi hs,hn] at hh
  simp only [factorization_eq_count]
  rw [min_le_iff] at hh ⊢
  exact hh.imp (fun e => by exact_mod_cast e) (fun e => by exact_mod_cast e)

theorem min_le_divisor_add {p q : ZPoly n} (hp : p ≠ 0) (hq : q ≠ 0) (hs : p+q ≠ 0) (v : Option (ZPoly n)) :
    min (place v (divisor p)) (place v (divisor q)) ≤ place v (divisor (p+q)) := by
  cases v with
  | none =>
    change min (-(p.totalDegree:ℤ)) (-(q.totalDegree:ℤ)) ≤ -((p+q).totalDegree:ℤ)
    have h := MvPolynomial.totalDegree_add p q
    omega
  | some v =>
    change min (factorization p v:ℤ) (factorization q v:ℤ) ≤ (factorization (p+q) v:ℤ)
    exact_mod_cast count_add hp hq hs v

end FunctionField
end
end ZilberPink.Precision.DiskMoments
