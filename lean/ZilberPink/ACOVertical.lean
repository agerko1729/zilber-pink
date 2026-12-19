import ZilberPink.ACOBranches
import ZilberPink.ACOGrowth
import ZilberPink.ACOPropagation

/-!
# Algebraic containment of a finite vertical hypersurface

Multiplying by the equation of the omitted divisor allows the
maximum argument to run on the ordinary compact closure, including
all parameters where the number of vertical roots changes.
-/

namespace ZilberPink.Coordinates.Radial

open Filter Set MvPolynomial
open scoped Topology

variable {d : ℕ} {S : Set (Vec d × ℂ)} {D : MvPolynomial (Fin (d+1)) ℂ}

theorem Family.exists_polynomial (h : Family S (value D)) :
    ∃ p : MvPolynomial (Fin (d+1)) ℂ, p ≠ 0 ∧ ∀ u ∈ S, value p u = 0 := by
  obtain ⟨a,F,hF,hg⟩ := h.exists_branches
  obtain ⟨p,k,hp,hk,hcontact⟩ := exists_contact a F hF D.totalDegree (value D) h.analytic
  have he (u) : value (p*D) u = value p u * value D u := map_mul _ _ _
  have hn : (p*D).totalDegree < k := (totalDegree_mul ..).trans_lt hk
  have hh : ∀ u ∈ S, value (p*D) u = 0 := by
    apply h.vanishes (a := a) (k := k) (by omega) (analytic_value (p*D))
    · exact fun u hu => by rw [he,hu,mul_zero]
    · intro ε hε
      filter_upwards [hg,hcontact ε hε] with y hy hle w hw
      obtain ⟨f,hf,rfl⟩ := hy w hw
      rw [he]
      exact hle f hf
    · exact h.small_at_infinity a (p*D) hn
  refine ⟨p,hp,fun u hu => ?_⟩
  exact (mul_eq_zero.mp ((he u).symm.trans (hh u hu))).resolve_right (h.avoids _ hu)

end ZilberPink.Coordinates.Radial
