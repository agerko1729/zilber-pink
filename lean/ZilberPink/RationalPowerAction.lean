import ZilberPink.AffinePowerPrincipal
import ZilberPink.ProjectiveDensity

/-!
# The affine power isomorphism commutes with arithmetic automorphisms
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open ModelObj
noncomputable section

variable {d : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0)

theorem vec_act (h : (obj p hp).M.StableOverAlgebraics) (σ : ArithmeticAut) (x : (obj p hp).X) :
    vec p (h.act σ x) = σ ∘ vec p x := by
  have he := (h.chart_act σ (nonzero p x)).2
  exact funext fun i => congrFun he i.succ

theorem vec_power_succ (k : ℕ) (x : (origin.power (obj p hp) (k+1)).X) :
    vec (powerPolynomial p (k+1)) ((powerIso p hp (k+1)).map x) =
      Fin.append (vec (powerPolynomial p k) ((powerIso p hp k).map x.fst)) (vec p x.snd) :=
  vec_join (powerPolynomial p k) p ⟨(powerIso p hp k).map x.fst,x.snd⟩

theorem powerIso_act (h : (obj p hp).M.StableOverAlgebraics) (k : ℕ)
    (hk : (obj (powerPolynomial p k) (powerPolynomial_ne_zero p hp k)).M.StableOverAlgebraics)
    (σ : ArithmeticAut) (x : (origin.power (obj p hp) k).X) :
    (powerIso p hp k).map ((origin.power_stable (obj p hp) origin_stable h k).act σ x) =
      hk.act σ ((powerIso p hp k).map x) := by
  apply vec_injective (powerPolynomial p k)
  rw [vec_act _ _ hk]
  clear hk
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [vec_power_succ,vec_power_succ,origin.power_act_succ (obj p hp) origin_stable h]
    rw [ih,vec_act _ _ h]
    funext i
    change Fin (d*k+d) at i
    induction i using Fin.addCases <;> simp

end
end ZilberPink.Coordinates.AffinePrincipal
