import ZilberPink.CMFiniteBounds
import ZilberPink.CMSeparateRelation

/-!
# A leading polynomial whose roots are singular moduli
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace AtInfinity

open Polynomial

abbrev Bivar := Polynomial (Polynomial ℂ)

def value (P : Bivar) (x y : ℂ) : ℂ := P.eval₂ (evalRingHom y) x

structure CMRoots (P : Bivar) : Prop where
  ne : P ≠ 0
  degree : ∀ i, (P.coeff i).natDegree ≤ P.leadingCoeff.natDegree
  roots : ∀ t, P.leadingCoeff.eval t = 0 → t ∈ jInvariant '' exceptional

def regular (P : Bivar) (x y : ℂ) : Prop :=
  value P (jInvariant x) (jInvariant y) = 0 ∧ P.leadingCoeff.eval (jInvariant y) ≠ 0

variable {P : Bivar}

theorem CMRoots.controls (h : CMRoots P) : Controls (regular P) := by
  obtain ⟨A,hA,hb⟩ := j_relation_bound P h.degree (fun t ht => h.roots t (isRoot_of_mem_roots ht))
  exact ⟨A,_,hA.le,fun _ _ _ hy hr => hb (mem_discIndex hy) hr.2 hr.1⟩

variable (σ : ℂ ≃+* ℂ)

def twist (P : Bivar) : Bivar := P.map (mapRingHom σ.toRingHom)

theorem degree_twist (P : Bivar) : (twist σ P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (map_injective σ.toRingHom σ.injective) P

theorem coeff_degree_twist (P : Bivar) (i : ℕ) : ((twist σ P).coeff i).natDegree = (P.coeff i).natDegree := by
  rw [twist,coeff_map]
  exact natDegree_map_eq_of_injective (f := σ.toRingHom) σ.injective _

theorem leading_twist (P : Bivar) : (twist σ P).leadingCoeff = P.leadingCoeff.map σ.toRingHom :=
  leadingCoeff_map_of_injective (map_injective σ.toRingHom σ.injective) P

theorem eval_twist (p : Polynomial ℂ) (x : ℂ) : (p.map σ.toRingHom).eval (σ x) = σ (p.eval x) := by
  rw [eval_map]
  exact eval₂_at_apply σ.toRingHom x

theorem value_twist (P : Bivar) (x y : ℂ) : value (twist σ P) (σ x) (σ y) = σ (value P x y) := by
  unfold value twist
  have h : (evalRingHom (σ y)).comp (mapRingHom σ.toRingHom) = σ.toRingHom.comp (evalRingHom y) :=
    RingHom.ext fun u => eval_twist σ u y
  rw [eval₂_map,h]
  exact (hom_eval₂ P (evalRingHom y) σ.toRingHom x).symm

theorem CMRoots.twist (h : CMRoots P) : CMRoots (twist σ P) := by
  have hi : Injective (mapRingHom σ.toRingHom) := map_injective _ σ.injective
  refine ⟨fun he => h.ne (map_injective _ hi (he.trans (Polynomial.map_zero _).symm)),fun i => ?_,?_⟩
  · rw [leading_twist,AtInfinity.twist,coeff_map]
    change ((P.coeff i).map σ.toRingHom).natDegree ≤ (P.leadingCoeff.map σ.toRingHom).natDegree
    simp only [natDegree_map_eq_of_injective (f := σ.toRingHom) σ.injective]
    exact h.degree i
  intro t ht
  obtain ⟨u,rfl⟩ := σ.surjective t
  rw [leading_twist,eval_twist,map_eq_zero] at ht
  obtain ⟨y,hy,rfl⟩ := h.roots u ht
  exact ⟨σ y,exceptional_stable hy σ,(map_jInvariant σ y).symm⟩

end AtInfinity
end
end ZilberPink.Legendre
