import ZilberPink.ConductorField
import ZilberPink.ConductorModel
import ZilberPink.CycloFiberOrbit
import ZilberPink.CycloDiscriminant

/-!
# Disjoint clusters above the conjugate parameters
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation
open CycloSpecialization (join specialize pencil equation at_pencil view_specialize)

namespace Pencil

variable {E : CoeffField} [NumberField E] {m N : ℕ} {t : ℂ} {r A : ℝ}
    (P : Pencil E m N t r A) {p : ℕ}
    (hp : Nat.Prime p) (hi : ∀ ζ : ℂ, IsPrimitiveRoot ζ p → Irreducible (specialize (pencil P.num P.den) ζ))
include hp hi

private theorem move {ξ u x y : ℂ} (hu : IsPrimitiveRoot u p)
    (hx : (equation P.num P.den ξ).eval x = 0) (hy : (equation P.num P.den u).eval y = 0)
    (he : ∃ τ : ℂ ≃+* ℂ, (∀ a : E, τ (a:ℂ) = a) ∧ τ ξ = u) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) ∧ σ x = y := by
  obtain ⟨τ,hτ,hh⟩ := he
  rw [← at_pencil] at hx hy
  have hv := CycloSpecialization.aut_value τ hτ hx
  rw [hh,← view_specialize] at hv
  rw [← view_specialize] at hy
  letI := CycloSpecialization.join_finite (E:=E) hp hu
  obtain ⟨σ,hσ,hxy⟩ := aut_root (hi u hu) hv hy
  refine ⟨τ.trans σ,fun a => ?_,hxy⟩
  rw [RingEquiv.trans_apply,hτ]
  exact hσ ⟨a,(show E ≤ join E u from le_sup_left) a.property⟩

theorem cluster (hr : 0 < r) (hA : 0 < A) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∃ (n : ℕ) (S : Finset ℂ), N ≤ n ∧ ConjugateSet E m n S ∧ ∀ x ∈ S,
      ‖x-t‖ < r ∧ ∃ ξ : ℂ, IsPrimitiveRoot ξ p ∧ (equation P.num P.den ξ).eval x = 0 ∧
        Module.finrank ℚ (join E ξ)*(m*N) ≤ Module.finrank ℚ E*m*n := by
  classical
  obtain ⟨V,hv,hV,hτ⟩ := conjugate_parameters E hp hζ
  have hn : 0 < N := by by_contra! h; have h' := P.low; simp [show N=0 by omega] at h'
  have hv' := Finset.card_pos.mpr ⟨ζ,hv⟩
  have hq : P.num.Monic := P.monic.map _
  have hc := CycloSpecialization.coprime_of_degree P.irreducible P.den_nonzero P.den_degree
  let f := fun u : V => equation P.num P.den u
  have H (u : V) : ∃ s : Finset ℂ, N ≤ s.card ∧ ∀ x ∈ s, (f u).eval x = 0 ∧ ‖x-t‖ < r := by
    have hu := (hV u u.property).1
    letI := CycloSpecialization.join_finite (E:=E) hp hu
    have hs : (f u).Separable := by
      unfold f
      rw [← at_pencil,← view_specialize]
      exact (hi u hu).separable.map
    refine count hr (CycloSpecialization.equation_degree hq P.den_degree u).monic hs (pow_pos hA 12) ?_
    rw [P.equation_eq]
    exact P.band _ (hu.norm'_eq_one hp.ne_zero).le
  choose s hs hs' using H
  let S := Finset.univ.biUnion s
  let n := V.card*N
  have hdeg (u : V) : Module.finrank ℚ (join E u)*(m*N) ≤ Module.finrank ℚ E*m*n := calc
    _ ≤ (Module.finrank ℚ E * V.card)*(m*N) := Nat.mul_le_mul_right _ (hV u u.property).2
    _ = _ := by unfold n; ring
  have hd (u v : V) (huv : u ≠ v) : Disjoint (s u) (s v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h₁ := (hs' u x hx).1
    have h₂ := (hs' v x hy).1
    have hr := CycloSpecialization.equation_regular hc h₁
    have he := (CycloSpecialization.equation_root _ _ _ _).mp h₁
    have hf := (CycloSpecialization.equation_root _ _ _ _).mp h₂
    exact huv (Subtype.ext (mul_left_cancel₀ hr (he.trans hf.symm)))
  have hcard : n ≤ S.card := by
    unfold n S
    rw [Finset.card_biUnion (fun u _ v _ huv => hd u v huv)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hs u)
  refine ⟨n,S,Nat.le_mul_of_pos_left _ hv',⟨Nat.mul_pos hv' hn,hcard,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨u,_,hx⟩ := Finset.mem_biUnion.mp hx
    let K := join E u
    letI := CycloSpecialization.join_finite (E:=E) hp (hV u u.property).1
    let q := specialize (pencil P.num P.den) u
    have hm : q.Monic := (CycloSpecialization.pencil_degree hq P.den_degree).monic.map _
    have hd : q.natDegree = m*N := by
      rw [← hm.natDegree_map (algebraMap K ℂ),view_specialize,at_pencil]
      exact (CycloSpecialization.equation_degree hq P.den_degree u).natDegree_eq.trans P.num_degree
    have he : q.eval₂ (algebraMap K ℂ) x = 0 := by
      rw [← eval_map,view_specialize,at_pencil]
      exact (hs' u x hx).1
    obtain ⟨J,hJ,hK,hx,he⟩ := Energy.Characters.Equation.field_of_root hm he
    rw [hd] at he
    exact ⟨J,hJ,(show E ≤ K from le_sup_left).trans hK,hx,he.trans (hdeg u)⟩
  · intro x hx y hy
    obtain ⟨u,_,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨v,_,hy⟩ := Finset.mem_biUnion.mp hy
    exact P.move hp hi (hV v v.property).1 (hs' u x hx).1 (hs' v y hy).1 (hτ _ u.property _ v.property)
  intro x hx
  obtain ⟨u,_,hx⟩ := Finset.mem_biUnion.mp hx
  exact ⟨(hs' u x hx).2,u,(hV u u.property).1,(hs' u x hx).1,hdeg u⟩

end Pencil
end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
