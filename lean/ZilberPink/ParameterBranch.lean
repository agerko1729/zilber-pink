import ZilberPink.ParameterDiscriminant
import ZilberPink.ParameterBoundRoots

/-!
# Polynomial bounds on all possible branch values of a plane equation
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

def SmallEquation (k : ℕ) (f : Poly) : Prop :=
  f.natDegree ≤ k ∧ ∃ (L : CoeffField) (_ : NumberField L) (N : ℕ),
    Module.finrank ℚ L ≤ k ∧ 0 < N ∧ N ≤ 2^k ∧ ∀ i, CoeffBound L N k k (f.coeff i)

/-- Use only for a nonzero equation with nonzero discriminant to certify good fibers. -/
def branchValues (f : Poly) := f.leadingCoeff.roots.toFinset ∪ f.discr.roots.toFinset

def branchDegree (k : ℕ) := k+2*k*k
def branchBits (k : ℕ) := k+CoeffBound.detCost (2*k) k (k+k+(k+1))
def branchCost (k : ℕ) := k + k*branchDegree k + CoeffBound.rootCost k (branchDegree k) (branchDegree k) (branchBits k)
def fieldHeight (k : ℕ) : ℝ := ((k+k)*k:ℕ)*Real.log 2

namespace SmallEquation
variable {k : ℕ} {f : Poly}

theorem heightData (h : SmallEquation k f) (hf : f ≠ 0) {P : Finset ℂ} (hP : branchValues f ⊆ P) :
    HeightData P k (fieldHeight k) f := by
  obtain ⟨hd,L,hL,N,hr,hn,ht,h⟩ := h
  letI := hL
  refine ⟨hf,hd,fun i => (h i).degree,fun z hz => hP (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hz)),?_⟩
  obtain ⟨K,hK,hF,σ,v,a,ha,hv,he⟩ := CoeffBound.height h hn ht
  refine ⟨K,hK,hF,σ,v,a,ha,hv.trans ?_,he⟩
  dsimp [fieldHeight]
  gcongr

theorem branch (h : SmallEquation k f) :
    (branchValues f).card ≤ branchDegree k ∧ ∀ z ∈ branchValues f, Clearing (branchCost k) (branchCost k) z := by
  obtain ⟨hd,L,hL,N,hr,hn,ht,h⟩ := h
  letI := hL
  let s := f.natDegree-1+f.natDegree
  have hs : s ≤ 2*k := by unfold s; omega
  have hb := CoeffBound.discriminant h
  have hl : CoeffBound L N k k f.leadingCoeff := h f.natDegree
  have he : s*k ≤ 2*k*k := Nat.mul_le_mul_right k hs
  have hh : CoeffBound.detCost s k (k+f.natDegree+(k+1)) ≤ branchBits k := by
    refine le_trans ?_ (Nat.le_add_left _ k)
    unfold CoeffBound.detCost
    gcongr
  constructor
  · have hm (p : Polynomial ℂ) : p.roots.toFinset.card ≤ p.natDegree :=
      (Multiset.toFinset_card_le _).trans (card_roots' _)
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((hm _).trans hl.degree) ((hm _).trans (hb.degree.trans he)))
  have hz {p : Polynomial ℂ} {M : ℕ} (ht' : 0 < M) (hM : M ≤ 2^(branchDegree k))
      (hv : CoeffBound L M (branchBits k) (branchDegree k) p) {z : ℂ} (hu : z ∈ p.roots.toFinset) :
      Clearing (branchCost k) (branchCost k) z := by
    apply (hv.root ht' hM (Multiset.mem_toFinset.mp hu)).mono
    · unfold branchCost
      have := Nat.mul_le_mul_right (branchDegree k) hr
      omega
    refine le_trans ?_ (Nat.le_add_left _ _)
    unfold CoeffBound.rootCost
    gcongr
  intro z hu
  rcases Finset.mem_union.mp hu with hu | hu
  · exact hz hn (ht.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
      (hl.mono (Nat.le_add_right ..) (Nat.le_add_right ..)) hu
  have hm : N^s ≤ 2^(branchDegree k) := by
    refine (Nat.pow_le_pow_left ht _).trans ?_
    rw [← pow_mul,mul_comm k]
    exact Nat.pow_le_pow_right (by decide) (he.trans (Nat.le_add_left ..))
  exact hz (pow_pos hn s) hm (hb.mono hh (he.trans (Nat.le_add_left ..))) hu

end SmallEquation
end Equation
end
end ZilberPink.Energy.Characters
