import ZilberPink.ModularValuationRanks
import ZilberPink.TriangleCuspInvariants

/-! Polynomial equations for the shifted reciprocal curve, including the parameter at infinity. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp TriangleCusp ModelObj

def RelatedValues {I : Type} (a c v : I → ℂ) : Prop :=
  ∀ i j, (v i - c i) - (v j - c j) = (a i - a j) * (v i - c i) * (v j - c j)

variable {I : Type} {a c u v : I → ℂ}

theorem OnCurve.relatedValues (h : OnCurve a c u) : RelatedValues a c (jInvariant ∘ u) := by
  intro i j
  rcases h with h|⟨t,h⟩
  · simp [comp_apply,(h i).2,(h j).2]
  have hi := sub_ne_zero.mpr (h i).2.1
  have hj := sub_ne_zero.mpr (h j).2.1
  simp only [comp_apply,(h i).2.2,(h j).2.2,add_sub_cancel_left]
  field_simp
  ring

theorem RelatedValues.curve (h : RelatedValues a c (jInvariant ∘ u)) (hu : ∀ i, u i ∉ twice) :
    OnCurve a c u := by
  let w := fun i => jInvariant (u i) - c i
  have he (i j) : w i - w j = (a i - a j)*w i*w j := h i j
  by_cases hf : ∀ i, w i = 0
  · exact Or.inl fun i => ⟨hu i,sub_eq_zero.mp (hf i)⟩
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  refine Or.inr ⟨a i + (w i)⁻¹,fun j => ?_⟩
  have hj : w j ≠ 0 := by
    intro e
    have hh := he i j
    rw [e,sub_zero,mul_zero] at hh
    exact hi hh
  have ht : a i + (w i)⁻¹ = a j + (w j)⁻¹ := by
    field_simp
    linear_combination -he i j
  rw [ht]
  exact ⟨hu j,fun e => inv_ne_zero hj (add_left_cancel (e.trans (add_zero _).symm)),by simp [w]⟩

theorem RelatedValues.ext_slot (hu : RelatedValues a c u) (hv : RelatedValues a c v) {i : I} (h : u i = v i) :
    u = v := by
  funext j
  have he := hu i j
  have hf := hv i j
  rw [← h] at hf
  let b := 1+(a i-a j)*(u i-c i)
  have hb : b ≠ 0 := by
    intro h₀
    have hz : u i = c i := by
      unfold b at h₀
      linear_combination he+(u j-c j)*h₀
    simp [b,hz] at h₀
  have hh : b*(u j-v j) = 0 := by
    unfold b
    linear_combination hf-he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hb)

variable {k : ℕ}

def graph (a c : Vec k) : Set (power k).X :=
  {x | RelatedValues a c (js (origin.slot line k) x)}

theorem mem_graph {a c : Vec k} {x : (power k).X} :
    x ∈ graph a c ↔ OnCurve a c (values (origin.slot line k) x) :=
  ⟨fun h => RelatedValues.curve h (fun i => AffineLine.coord_notMem (origin.slot line k i x)),fun h => h.relatedValues⟩

theorem closed_graph (a c : Vec k) : IsClosed (graph a c) := by
  let D := fun i : Fin k => MvPolynomial.X i - MvPolynomial.C (c i)
  let F := fun i j : Fin k => D i - D j - MvPolynomial.C (a i - a j) * D i * D j
  have h (i j : Fin k) := (AffinePrincipal.closed_zero (1 : PrimeChart.Pol k) one_ne_zero (F i j)).preimage
    (regular_invariants k).continuous
  have e : graph a c = ⋂ i, ⋂ j, {x | MvPolynomial.eval (js (origin.slot line k) x) (F i j) = 0} := by
    ext x
    simp only [graph,RelatedValues,mem_iInter,mem_setOf_eq,F,D,map_sub,map_mul,MvPolynomial.eval_C,
      MvPolynomial.eval_X,sub_eq_zero]
  rw [e]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  simpa only [preimage_setOf_eq,invariants,comp_apply,into,AffinePrincipal.back_into] using h i j

end
end ZilberPink.Legendre.ModularValuation
