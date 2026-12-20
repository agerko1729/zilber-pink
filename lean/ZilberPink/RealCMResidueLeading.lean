import ZilberPink.RealScaleRepresentative
import ZilberPink.RealCMLeading

/-!
# A homogeneous equation at a negligibly small dilation
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates MvPolynomial Precision.RealScale
variable {k : ℕ} {D : Precision.RealScale.Data} {x : Fin k → D.R} {a : D.R}

theorem reduce_leading (ha : D.reduce a = 0) {p : Poly k}
    (h : ∀ᶠ n in (D.L : Filter ℕ), ∃ v : Vec k, eval v p = 0 ∧ D.coord n ∘ x = (D.coord n a) • v) :
    D.reduce (D.ev x (leading p)) = 0 := by
  let b : D.R := ∑ i ∈ Finset.range (p.totalDegree+1), a^(p.totalDegree-i) * D.ev x (homogeneousComponent i p)
  have he : D.reduce b = 0 := by
    apply D.reduce_of_zero
    filter_upwards [h] with n hn
    obtain ⟨v,hv,hx⟩ := hn
    simp only [b,map_sum,map_mul,map_pow,Precision.RealScale.Data.ev_coord,hx]
    calc
      _ = ∑ i ∈ Finset.range (p.totalDegree+1), D.coord n a ^ p.totalDegree * eval v (homogeneousComponent i p) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Chow.eval_smul_of_homogeneous (homogeneousComponent_isHomogeneous i p),←mul_assoc,←pow_add,
          Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      _ = 0 := by rw [← Finset.mul_sum,←map_sum,sum_homogeneousComponent,hv,mul_zero]
  simp only [b,map_sum,map_mul,map_pow,ha] at he
  rw [Finset.sum_eq_single p.totalDegree] at he
  · simpa only [Nat.sub_self,pow_zero,one_mul,leading] using he
  · intro i hi hn
    have hh := Finset.mem_range.mp hi
    rw [zero_pow (show p.totalDegree - i ≠ 0 by omega),zero_mul]
  simp
end
end ZilberPink.Legendre.RealCM
