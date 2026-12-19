import ZilberPink.QCCurve
import ZilberPink.QTRational
import ZilberPink.RegularRelations

/-!
# One denominator for the entries of a regular Jacobian
-/

namespace ZilberPink.Separation.Curve

open Filter Specialization
open scoped Topology

variable {d n : ℕ} {g : Point d → Point n}

def RegularJacobian (g : Point d → Point n) : Prop :=
  ∀ i j, Coordinates.RegularOverAlgebraics g (fun x => fderiv ℂ g x (Pi.single j 1) i)

theorem RegularJacobian.common (hg : RegularJacobian g) :
    ∃ (D : AlgPol n) (P : Fin n → Fin d → AlgPol n), ∀ᶠ x in 𝓝 0,
      value (g x) D ≠ 0 ∧ ∀ i j, fderiv ℂ g x (Pi.single j 1) i = value (g x) (P i j) / value (g x) D := by
  classical
  let I := Fin n × Fin d
  have hx (k : I) : ∃ p q : AlgPol n, ∀ᶠ x in 𝓝 0,
      value (g x) q ≠ 0 ∧ fderiv ℂ g x (Pi.single k.2 1) k.1 = value (g x) p / value (g x) q :=
    hg k.1 k.2
  choose p q he using hx
  let D := ∏ k, q k
  let r := fun k => ∏ j ∈ Finset.univ.erase k, q j
  refine ⟨D,fun i j => p (i,j) * r (i,j),?_⟩
  filter_upwards [eventually_all.mpr he] with x h
  have hd : value (g x) D ≠ 0 := by
    unfold D
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (h k).1
  refine ⟨hd,fun i j => ?_⟩
  have ht : D = q (i,j) * r (i,j) := (Finset.mul_prod_erase _ _ (Finset.mem_univ (i,j))).symm
  have heq := (h (i,j)).2
  rw [heq,ht,map_mul,map_mul]
  exact (mul_div_mul_right _ _ (right_ne_zero_of_mul (by rwa [ht,map_mul] at hd))).symm

end ZilberPink.Separation.Curve
