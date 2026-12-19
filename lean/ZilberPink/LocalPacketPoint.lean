import ZilberPink.LocalPacketHeight
import ZilberPink.LocalPacketOrbit

/-!
# Arithmetic cost of a root over extra constants

The field of the root includes all the prescribed
constants. Absolute-height estimates survive every
further extension of that field.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {E : CoeffField} [NumberField E] (hg : Gaussian.field ≤ E)

omit [NumberField E] in
theorem exists_I (hg : Gaussian.field ≤ E) :
    ∃ J : 𝓞 E, J^2 = -1 ∧ coeffMap (algebraMap E ℂ) J = Complex.I := by
  let i : E := ⟨Complex.I,hg (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩
  have he : i^2 = -1 := Subtype.ext Complex.I_sq
  have hi : IsIntegral ℤ i := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [he]
    exact isIntegral_one.neg
  exact ⟨⟨i,hi⟩,Subtype.ext he,rfl⟩

variable {f : Polynomial (𝓞 E)} (hf : f.Monic) (hi : Irreducible (embed f)) (hd : 0 < f.natDegree)
    {H : ℝ} (hp : 0 ≤ H) (hm : Measures f (Real.exp H)) {z : ℂ} (hz : (view (embed f)).eval z = 0)
include hf hi hd hp hm hz

theorem height_of_root :
    ∃ h : ℕ, (f.natDegree:ℝ)*(1+h) ≤ 2*(f.natDegree+H) ∧
      ∀ (F : CoeffField) [NumberField F], E ≤ F → ∀ y : F, (y:ℂ) = z → HeightLE y h := by
  have hd' : (0:ℝ) < f.natDegree := Nat.cast_pos.mpr hd
  let h := ⌈2*H/f.natDegree⌉₊
  have h₁ : 2*H ≤ (h:ℝ)*f.natDegree := (div_le_iff₀ hd').mp (Nat.le_ceil _)
  have h₂ : ((h:ℝ)-1)*f.natDegree ≤ 2*H := (le_div_iff₀ hd').mp
    (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*H/f.natDegree by positivity)])
  refine ⟨h,by linarith,?_⟩
  intro F hF hs y hy
  let τ := (IntermediateField.inclusion hs).toRingHom
  have he : ((embed f).map τ).eval y = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_zero,← eval₂_at_apply,← eval_map,Polynomial.map_map]
    change (view (embed f)).eval (y:ℂ) = 0
    rwa [hy]
  have hb := absoluteHeight_le hf hi hm τ he
  rw [Real.log_exp] at hb
  have ha : absoluteHeight y ≤ (h:ℝ)/2 := by nlinarith only [hb,h₁,hd']
  have he := (div_le_iff₀ (show (0:ℝ) < Module.finrank ℚ F by exact_mod_cast Module.finrank_pos)).mp ha
  have hh := mul_nonneg (show (0:ℝ) ≤ h*Module.finrank ℚ F by positivity)
    (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])
  exact he.trans (by nlinarith only [hh])

include hg in
theorem arithmeticCost_root :
    ∃ h : ℕ, Locus.ArithmeticCost (fun _ : Fin 1 => z) (Module.finrank ℚ E*f.natDegree) h ∧
      (f.natDegree:ℝ)*(1+h) ≤ 2*(f.natDegree+H) := by
  obtain ⟨h,hc,hh⟩ := height_of_root hf hi hd hp hm hz
  have he : (embed f).eval₂ (algebraMap E ℂ) z = 0 := by rwa [← eval_map]
  obtain ⟨J,hJ,he,hy,hr⟩ := Energy.Characters.Equation.field_of_root (hf.map _) he
  exact ⟨h,⟨J,hJ,hg.trans he,fun _ => hy,hr.trans (Nat.mul_le_mul_left _ natDegree_map_le),
    fun F hF hv v h' i => hh F (he.trans hv) (v i) (congrFun h' i)⟩,hc⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket
