import ZilberPink.RecordData
import ZilberPink.AmplifiedValue

/-!
# A rational open on which all auxiliary variations can be pulled back
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

namespace Recording

variable {q : RatPol d} {hq : q ≠ 0} {Y : Subvariety (openObj q hq).X}
  (R : Recording (rationalMap d q) (rationalMap_ne hq) Y)

def amplifiers := ∀ j : R.J, Amplifier (R.target j) (R.dim+1)
def sample : (openObj q hq).X := R.good.choose
def atPoint (x : (openObj q hq).X) : Vec R.dim := write R.lift (back _ x).val

theorem atPoint_proj (x : (openObj q hq).X) : read R.proj (R.atPoint x) = (back _ x).val :=
  R.left _

variable (K : R.amplifiers)

def product : RatPol R.dim :=
  bind₁ R.proj q * ∏ j, bind₁ (fun _ => R.scalar j) (K j).q

theorem product_ne (u : Vec R.dim) : value u (R.product K) ≠ 0 ↔
    read R.proj u ∈ region (rationalMap d q) ∧
    ∀ j, (fun _ => value u (R.scalar j)) ∈ region (rationalMap 1 (K j).q) := by
  simp only [product,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,value_bind]
  rfl

theorem product_atPoint {x : (openObj q hq).X} (hx : x ∈ (Y : Set (openObj q hq).X)) :
    value (R.atPoint x) (R.product K) ≠ 0 := by
  rw [product_ne,atPoint_proj]
  refine ⟨(back _ x).property,fun j => ?_⟩
  have he : value (R.atPoint x) (R.scalar j) = R.target j := (R.eqn x).mp hx j
  rw [he]
  exact (K j).hw

end Recording

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
