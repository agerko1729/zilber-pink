import ZilberPink.RealCMResidueScale

/-!
# The normalized coordinates of a tuple of CM points are real modulo negligible errors
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance RatioLog Precision
variable {L : Ultrafilter ℕ} {m : ℕ → ℕ} (hm : Tendsto m (L : Filter ℕ) atTop)
local notation "D" => cuspScale hm
variable {x y : ℕ → ℂ}

include hm in
theorem InRange.imaginary_small (hy : InRange m y) :
    Negligible L (width ∘ m) 12 (fun n => ((normalized m y n).im:ℂ)) := by
  obtain ⟨C,hC,h⟩ := imaginary_bound
  let a := factor hm
  have hr : (D).reduce ((D).const (C:ℂ)*a^2 + (D).const 2*a) = 0 := by
    rw [map_add,map_mul,map_pow,map_mul,show (D).reduce a = 0 from reduce_factor hm]
    simp
  apply Negligible.of_pow (k:=2) (cuspScale hm).good
  refine (((D).reduce_zero _).mp hr).of_norm_le ?_
  filter_upwards [hm.eventually h,hm.eventually modulus_pos] with n hn hp
  let t := ‖modulus (m n)‖⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr hp.le
  have he : t*‖modulus (m n)‖ = 1 := inv_mul_cancel₀ hp.ne'
  have hh := mul_le_mul_of_nonneg_left (hn _ (hy n).1 (hy n).2) (sq_nonneg t)
  change ‖(((normalized m y n).im:ℂ)^2)‖ ≤ ‖(C:ℂ) * (t:ℂ)^2 + 2*(t:ℂ)‖
  have hg : (C:ℂ)*(t:ℂ)^2+2*(t:ℂ) = ((C*t^2+2*t:ℝ):ℂ) := by push_cast; rfl
  rw [hg,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ C*t^2+2*t)]
  change (((t:ℂ)*jInvariant (y n)).im)^2 ≤ _
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,mul_pow]
  refine hh.trans_eq ?_
  change t^2*(C+2*‖modulus (m n)‖) = _
  linear_combination 2*t*he

def Principal (m : ℕ → ℕ) (x : ℕ → ℂ) : Prop := ∀ n, jInvariant (x n) = modulus (m n)

theorem Principal.nonzero (hx : InRange m x) (hp : Principal m x) : (D).reduce (sample hm hx) ≠ 0 := by
  intro h
  have hh := (((D).reduce_zero _).mp h).tendsto_zero (D).good
  have he : ∀ᶠ n in (L : Filter ℕ), ‖normalized m x n‖ = 1 := by
    filter_upwards [hm.eventually modulus_pos] with n hn
    rw [normalized,hp n,norm_mul,norm_scaleAt,inv_mul_cancel₀ hn.ne']
  have ht : Tendsto (fun n => ‖normalized m x n‖) (L : Filter ℕ) (𝓝 (0:ℝ)) := by
    simpa only [norm_zero] using hh.norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (ht.congr' he))
end
end ZilberPink.Legendre.RealCM
