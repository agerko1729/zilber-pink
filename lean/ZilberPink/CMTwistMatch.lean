import ZilberPink.CMBivarWitness
import ZilberPink.CMGaloisMatch

/-!
# Matching conjugate bivariate equations on all exceptional pairs
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace AtInfinity

open Polynomial

variable {P : Bivar}

/-- Match the algebraic values of finitely many witnesses and the
leading roots. There is no algebraicity hypothesis on the coefficients. -/
theorem CMRoots.matching (h : CMRoots P) :
    ∃ U : Set (ℂ ≃+* ℂ), U.Finite ∧ ∀ σ : ℂ ≃+* ℂ, ∃ τ ∈ U,
      ∀ x ∈ exceptional, ∀ y ∈ exceptional, regular P x y → regular (AtInfinity.twist τ P) (σ x) (σ y) := by
  let S := {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧ regular P z.1 z.2}
  let u := fun z : S => jInvariant z.val.1
  let v := fun z : S => jInvariant z.val.2
  obtain ⟨T,hT⟩ := witnesses u v P.natDegree P.leadingCoeff.natDegree
  let R := {z | P.leadingCoeff.IsRoot z}
  let W := u '' (T : Set S) ∪ v '' (T : Set S) ∪ R
  have hf : W.Finite := ((T.finite_toSet.image u).union (T.finite_toSet.image v)).union
    (finite_setOf_isRoot (leadingCoeff_ne_zero.mpr h.ne))
  have ha : ∀ x ∈ W, IsAlgebraic ℚ x := by
    rintro _ ((⟨z,_,rfl⟩ | ⟨z,_,rfl⟩) | hz)
    · exact exceptional_j_algebraic z.property.1
    · exact exceptional_j_algebraic z.property.2.1
    obtain ⟨y,hy,rfl⟩ := h.roots _ hz
    exact exceptional_j_algebraic hy
  obtain ⟨U,hU,hW⟩ := finite_matching hf ha
  refine ⟨U,hU,fun σ => ?_⟩
  obtain ⟨τ,hτ,he⟩ := hW σ
  let Q := AtInfinity.twist τ P
  let K := AtInfinity.twist σ.symm Q
  have hk (s t : ℂ) : value K s t = σ.symm (value Q (σ s) (σ t)) := by
    simpa only [RingEquiv.symm_apply_apply] using value_twist σ.symm Q (σ s) (σ t)
  have hh : ∀ z : S, value K (u z) (v z) = 0 := by
    refine hT K (by simp [K,Q,degree_twist]) (fun i => ?_) fun z hz => ?_
    · simpa only [K,Q,coeff_degree_twist] using h.degree i
    have hu : σ (u z) = τ (u z) := he (Or.inl (Or.inl ⟨z,hz,rfl⟩))
    have hv : σ (v z) = τ (v z) := he (Or.inl (Or.inr ⟨z,hz,rfl⟩))
    have hp : value P (u z) (v z) = 0 := z.property.2.2.1
    simp only [hk,hu,hv,Q,value_twist,hp,map_zero]
  refine ⟨τ,hτ,fun x hx y hy hr => ?_⟩
  unfold regular
  rw [← map_jInvariant,← map_jInvariant]
  constructor
  · have hv := hh ⟨(x,y),hx,hy,hr⟩
    rw [hk,map_eq_zero] at hv
    exact hv
  intro hzero
  obtain ⟨t,ht⟩ := τ.surjective (σ (jInvariant y))
  rw [leading_twist,← ht,eval_twist,map_eq_zero] at hzero
  have hc : σ t = τ t := he (Or.inr hzero)
  rw [σ.injective (hc.trans ht)] at hzero
  exact hr.2 hzero

end AtInfinity
end
end ZilberPink.Legendre
