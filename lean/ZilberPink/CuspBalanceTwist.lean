import ZilberPink.CuspBalanceIndex
import ZilberPink.CMBivarWitness
import ZilberPink.CMGaloisMatch

/-!
# Finite witnesses for twisting a complex equation on CM pairs

A field automorphism need only be matched on the algebraic coordinates
of finitely many CM pairs to give a twisted equation valid at all CM
pairs. No field of definition of the equation is assumed.
-/

namespace ZilberPink.Legendre.CuspBalance

open Filter CM Delta Set
open scoped Topology
noncomputable section

open AtInfinity

def innerDegree (P : Bivar) : ℕ := P.support.sup fun i => (P.coeff i).natDegree

theorem degree_le_inner (P : Bivar) (i : ℕ) : (P.coeff i).natDegree ≤ innerDegree P := by
  by_cases h : P.coeff i = 0
  · simp [h]
  exact Finset.le_sup (f:=fun i => (P.coeff i).natDegree) (Polynomial.mem_support_iff.mpr h)

theorem finite_twists (P : Bivar) :
    ∃ U : Set (ℂ ≃+* ℂ), U.Finite ∧ ∀ σ : ℂ ≃+* ℂ, ∃ τ ∈ U, ∀ x ∈ exceptional, ∀ y ∈ exceptional,
      value P (jInvariant x) (jInvariant y) = 0 →
      value (AtInfinity.twist τ P) (jInvariant (σ x)) (jInvariant (σ y)) = 0 := by
  let S := {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧ value P (jInvariant z.1) (jInvariant z.2) = 0}
  let u := fun z : S => jInvariant z.val.1
  let v := fun z : S => jInvariant z.val.2
  obtain ⟨T,hT⟩ := witnesses u v P.natDegree (innerDegree P)
  let W := u '' (T : Set S) ∪ v '' (T : Set S)
  have hf : W.Finite := (T.finite_toSet.image u).union (T.finite_toSet.image v)
  have ha : ∀ x ∈ W, IsAlgebraic ℚ x := by
    rintro _ (⟨z,_,rfl⟩ | ⟨z,_,rfl⟩)
    · exact exceptional_j_algebraic z.property.1
    · exact exceptional_j_algebraic z.property.2.1
  obtain ⟨U,hU,hW⟩ := finite_matching hf ha
  refine ⟨U,hU,fun σ => ?_⟩
  obtain ⟨τ,hτ,he⟩ := hW σ
  let Q := AtInfinity.twist τ P
  let K := AtInfinity.twist σ.symm Q
  have hk (s t : ℂ) : value K s t = σ.symm (value Q (σ s) (σ t)) := by
    simpa only [RingEquiv.symm_apply_apply] using value_twist σ.symm Q (σ s) (σ t)
  have hh : ∀ z : S, value K (u z) (v z) = 0 := by
    refine hT K (by simp [K,Q,degree_twist]) (fun i => ?_) fun z hz => ?_
    · simpa only [K,Q,coeff_degree_twist] using degree_le_inner P i
    have hu : σ (u z) = τ (u z) := he (.inl ⟨z,hz,rfl⟩)
    have hv : σ (v z) = τ (v z) := he (.inr ⟨z,hz,rfl⟩)
    have hp : value P (u z) (v z) = 0 := z.property.2.2
    simp only [hk,hu,hv,Q,value_twist,hp,map_zero]
  refine ⟨τ,hτ,fun x hx y hy hr => ?_⟩
  have hv := hh ⟨(x,y),hx,hy,hr⟩
  rw [hk,map_eq_zero] at hv
  rw [← map_jInvariant,← map_jInvariant]
  exact hv

def Equation (P : Bivar) (x y : ℂ) := value P x y = 0

theorem stableBalance_of_twists {d e : ℕ} {P : Bivar}
    (h : ∀ σ : ℂ ≃+* ℂ, Balanced d e (Equation (AtInfinity.twist σ P))) :
    StableBalance d e (Equation P) := by
  obtain ⟨U,hU,hu⟩ := finite_twists P
  refine ⟨fun x y => ∃ τ ∈ U, Equation (AtInfinity.twist τ P) x y,?_,?_⟩
  · choose c hc using h
    obtain ⟨C,hC⟩ := (hU.image c).bddAbove
    refine ⟨C,fun t ht x y hx hy ⟨σ,hσ,hp⟩ => ?_⟩
    exact (hc σ t ht x y hx hy hp).trans (mul_le_mul_of_nonneg_right (hC ⟨σ,hσ,rfl⟩) (by positivity))
  intro x hx y hy hp σ
  obtain ⟨τ,hτ,h⟩ := hu σ
  exact ⟨τ,hτ,h x hx y hy hp⟩

end
end ZilberPink.Legendre.CuspBalance
