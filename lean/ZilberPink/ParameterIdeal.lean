import ZilberPink.ParameterRootIdentity
import ZilberPink.AffineConnected
import Mathlib.RingTheory.Nullstellensatz

/-!
# The prime ideal of a connected sheet of the simultaneous root space
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace System
open Coordinates
variable {P : Finset ℂ} {n : ℕ} (S : System P n) (b : S.graph)

def embed (x : S.graph) : Vec (n+1) := Fin.cons (S.proj x).val (S.coords x)

theorem continuous_embed : Continuous S.embed := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_subtype_val.comp S.cont
  | succ j => exact (continuous_apply j).comp S.cont_coords

theorem injective_embed : Injective S.embed := by
  intro x y h
  exact Subtype.ext (Prod.ext (Subtype.ext (congrFun h 0)) (funext fun j => congrFun h j.succ))

def ideal := MvPolynomial.vanishingIdeal ℂ (range (S.position b))

theorem in_ideal (p : PrimeChart.Pol (n+1)) :
    p ∈ S.ideal b ↔ ∀ x, MvPolynomial.eval (S.position b x) p = 0 := by
  exact ⟨fun h x => h _ ⟨x,rfl⟩,by rintro h _ ⟨x,rfl⟩; exact h x⟩

theorem prime : (S.ideal b).IsPrime := by
  constructor
  · intro he
    have hf : (1 : PrimeChart.Pol (n+1)) ∈ S.ideal b := by rw [he]; trivial
    exact one_ne_zero ((map_one _).symm.trans ((S.in_ideal b _).mp hf (S.center b)))
  intro p q hpq
  by_cases hp : p ∈ S.ideal b
  · exact Or.inl hp
  right
  rw [S.in_ideal] at hp hpq ⊢
  push Not at hp
  obtain ⟨x,hx⟩ := hp
  refine S.identity b (g := fun t => MvPolynomial.eval t q) (x := x)
    (fun _ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q) ?_
  have hc : Continuous (fun y => MvPolynomial.eval (S.position b y) p) :=
    p.continuous_eval.comp (S.continuous_embed.comp continuous_subtype_val)
  filter_upwards [hc.continuousAt.eventually_ne hx] with y hy
  have hh := hpq y
  rw [map_mul,mul_eq_zero] at hh
  exact hh.resolve_left hy

def componentPrime : PrimeChart.Spec (n+1) := ⟨S.ideal b,S.prime b⟩

end System
end Equation
end
end ZilberPink.Energy.Characters
