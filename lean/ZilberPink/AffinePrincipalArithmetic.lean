import ZilberPink.AffinePrincipalProjection
import ZilberPink.AALCoverProjection

/-!
# Algebraic coefficients give a stable model of the complement
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

variable (ha : ArithmeticProjection.Algebraic p)

include ha in
theorem stable (hp : p ≠ 0) : (obj p hp).M.StableOverAlgebraics := by
  intro σ x
  let v := back p x
  have hv : σ ∘ v.val ∈ region p := by
    change MvPolynomial.eval (σ ∘ v.val) p ≠ 0
    rw [eval_arithmetic σ _ ha,map_ne_zero]
    exact v.property
  let y := into p ⟨_,hv⟩
  have he : y.val = (Ambient.stable (d+1)).act σ x.val := by
    have hx : Ambient.embed v.val = x.val := congrArg Subtype.val (into_back p x)
    exact (Ambient.embed_equivariant σ v.val).trans (congrArg _ hx)
  obtain ⟨c,hc,hh⟩ := (Ambient.stable (d+1)).act_spec σ x.val
  rw [← he] at hh
  exact ⟨y,c,hc,hh⟩

end AffinePrincipal
end
end ZilberPink.Coordinates
