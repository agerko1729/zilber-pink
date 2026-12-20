import ZilberPink.GaugeDescentBasic
import ZilberPink.AffinePrincipalArithmetic
import ZilberPink.AffinePointPolynomial
import ZilberPink.AALGraph

/-!
# Coefficient specialization for every finite tuple of complex numbers
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

open AffineTest MvPolynomial AffinePrincipal
variable {I ι : Type} [Fintype I] [Countable ι]

theorem specialize_tuple (x : I → ℂ) (S : ι → Set (I → ℂ)) (ht : ∀ i, Test (S i))
    (hc : ∀ σ : ArithmeticAut, ∃ i, σ ∘ x ∈ S i) :
    ∃ (σ : ArithmeticAut) (i : ι) (y : I → ℂ), (∀ j, IsAlgebraic ℚ (y j)) ∧ σ ∘ x ∈ S i ∧ y ∈ S i := by
  classical
  let e := Fintype.equivFin I
  let p : PrimeChart.Pol (Fintype.card I) := 1
  have hp : p ≠ 0 := one_ne_zero
  have ha : PrimeChart.ArithmeticProjection.Algebraic p := by
    intro t
    unfold p
    rw [coeff_one]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  let B := obj p hp
  let h := stable p ha hp
  let w : region p := ⟨x ∘ e.symm,by simp [region,p]⟩
  let a : B.X := into p w
  let v (z : B.X) := (back p z).val ∘ e
  have hv (q : Poly I) : IsClosed {z : B.X | eval (v z) q = 0} := by
    simpa only [eval_rename] using closed_zero p hp (rename e q)
  have he : v a = x := by
    unfold v a
    rw [back_into]
    exact funext fun i => congrArg x (e.symm_apply_apply i)

  have hb (σ : ArithmeticAut) : v (h.act σ a) = σ ∘ x := by
    rw [← he]
    have hh := (h.chart_act σ (nonzero p a)).2
    exact funext fun i => congrFun hh (e i).succ
  obtain ⟨σ,i,z,hz,ht',hs⟩ := specialize_tests h a v S hv ht (fun σ => by rw [hb];exact hc σ)
  exact ⟨σ,i,v z,fun j => h.chart_algebraic hz (nonzero p z) (e j).succ,hb σ ▸ ht',hs⟩

end GaugeDescent
end
end ZilberPink.Coordinates
