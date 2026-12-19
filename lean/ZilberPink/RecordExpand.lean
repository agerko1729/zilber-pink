import ZilberPink.RecordSlots

/-!
# Expanding the equations with variable coefficients
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

namespace Slots

variable (F : Finset (Pol d)) (e : Slot F ≃ Fin n) (t : Slot F → ℕ)

def expand (f : F) : RatPol n :=
  ∑ a : f.val.support, readAt F e t (.inr ⟨f,a⟩) *
    ∏ i ∈ a.val.support, proj F e t i ^ a.val i

theorem eval_expand (v : Vec d) (f : F) :
    value (write (lift F e t) v) (expand F e t f) = eval v f.val := by
  simp only [expand,map_sum,map_mul,map_prod,map_pow,proj,read_lift,coords,Sum.elim_inr,
    Sum.elim_inl,eval_C,eval_X,coeffAt]
  rw [eval_eq]
  exact Finset.sum_coe_sort _ (fun a => f.val.coeff a * ∏ i ∈ a.support, v i ^ a i)

def scalar : Labels F → RatPol n :=
  Sum.elim (fun b => readAt F e t (.inr b)) (expand F e t)
def target : Labels F → ℂ := Sum.elim (coeffAt F) (fun _ => 0)

theorem test (v : Vec d) :
    (∀ j, value (write (lift F e t) v) (scalar F e t j) = target F j) ↔ ∀ f ∈ F, eval v f = 0 := by
  constructor
  · intro h f hf
    exact (eval_expand F e t v ⟨f,hf⟩).symm.trans (h (.inr ⟨f,hf⟩))
  rintro h (b|f)
  · simp [scalar,target,read_lift,coords]
  exact (eval_expand F e t v f).trans (h f.val f.property)

end Slots

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
