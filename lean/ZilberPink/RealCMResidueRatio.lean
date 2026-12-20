import ZilberPink.RealCMResidueReal

/-!
# Algebraic ratios with the principal slot force equality of the original moduli
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance RatioLog Precision
variable {L : Ultrafilter ℕ} {m : ℕ → ℕ} (hm : Tendsto m (L : Filter ℕ) atTop)
local notation "D" => cuspScale hm
variable {x y : ℕ → ℂ}

variable (hx : InRange m x) (hy : InRange m y) (hp : Principal m x) {α : ℂ}
include hp

theorem Principal.ratio (ha : IsAlgebraic ℚ α)
    (he : (D).reduce (sample hm hx) = (D).emb α * (D).reduce (sample hm hy)) :
    ∀ᶠ n in (L : Filter ℕ), jInvariant (x n) = jInvariant (y n) := by
  have hα : α ≠ 0 := by
    intro h
    rw [h,map_zero,zero_mul] at he
    exact hp.nonzero hm hx he
  by_contra hn
  obtain ⟨C,hC,h⟩ := slope_gap hα ha
  let t : (D).R := ⟨fun n => (rate (m n):ℂ),moderate_rate hm⟩
  let z := (D).const (C:ℂ) * t * (sample hm hx - (D).const α * sample hm hy)
  have hz : (D).reduce z = 0 := by
    unfold z
    rw [map_mul,map_sub,map_mul (D).reduce ((D).const α),he]
    exact mul_eq_zero_of_right _ (sub_self _)
  have hh := (((D).reduce_zero _).mp hz).tendsto_zero (D).good
  have ht : ∀ᶠ n in (L : Filter ℕ), 1 ≤ ‖z.val n‖ := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn,hm.eventually h,hm.eventually modulus_pos] with n hn hu hv
    have hk := hu _ (hy n).1 (hy n).2 (fun h' => hn ((hp n).trans h'.symm))
    change 1 ≤ ‖(C:ℂ) * (rate (m n):ℂ) * (normalized m x n - α * normalized m y n)‖
    rw [normalized,normalized,hp n,mul_left_comm α,←mul_sub,norm_mul,norm_mul,norm_mul,norm_scaleAt,
      Complex.norm_real,Real.norm_of_nonneg hC.le,Complex.norm_real,Real.norm_of_nonneg (rate_pos _).le]
    calc
      1 = ‖modulus (m n)‖⁻¹ * ‖modulus (m n)‖ := (inv_mul_cancel₀ hv.ne').symm
      _ ≤ ‖modulus (m n)‖⁻¹ * (C * rate (m n) * ‖modulus (m n) - α*jInvariant (y n)‖) :=
        mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hv.le)
      _ = _ := by ring
  have := ge_of_tendsto hh.norm ht
  rw [norm_zero] at this
  exact not_le_of_gt zero_lt_one this

theorem Principal.ratio_eq_one (ha : IsAlgebraic ℚ α)
    (he : (D).reduce (sample hm hx) = (D).emb α * (D).reduce (sample hm hy)) : α = 1 := by
  have ht := hp.ratio hm hx hy ha he
  have hv : (D).reduce (sample hm hx) = (D).reduce (sample hm hy) := by
    rw [←sub_eq_zero,←map_sub]
    refine (D).reduce_of_zero (ht.mono fun n hn => ?_)
    change normalized m x n - normalized m y n = 0
    rw [normalized,normalized,hn,sub_self]
  rw [←hv] at he
  apply (D).emb.injective
  rw [map_one]
  apply mul_right_cancel₀ (hp.nonzero hm hx)
  rwa [one_mul,eq_comm]
end
end ZilberPink.Legendre.RealCM
