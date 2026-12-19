import ZilberPink.DiskMeasureExtend
import ZilberPink.DiskMomentsCutoff
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Compactly supported tests and their representing measure
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace MeasureConstruction

variable {n : ℕ} {f g : Vec n → ℝ} {d e : ℝ}

open MeasureTheory RealRMK CompactlySupported Set
open scoped ENNReal
variable {M ρ : ℝ}

private def values : C_c(Vec n,ℝ) →ₗ[ℝ] (Vec n → ℝ) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Supported (Λ : C_c(Vec n,ℝ) →ₚ[ℝ] ℝ) (f : Vec n → ℝ) (M ρ : ℝ) : Prop :=
  ∀ (d a b : ℝ) (x : C_c(Vec n,ℝ)), Cone d (fun z => a+b*f z+x z) → 0 ≤ d*M+a+b*ρ+Λ x

theorem exists_supported (hf : ∀ z, f z ∈ Set.Icc 0 1) (h : Positive f M ρ) :
    ∃ Λ, Supported Λ f M ρ := by
  have h₁ (x : C_c(Vec n,ℝ)) : ∃ B, ∀ z, |values x z| ≤ B :=
    ⟨_,fun z => x.toBoundedContinuousFunction.norm_coe_le_norm z⟩
  obtain ⟨l,hl⟩ := extend values hf h h₁
  have hm : Monotone l := by
    intro x y hxy
    have ht := hl 0 0 0 (y-x) (cone_nonneg le_rfl (fun z => by
      change 0 ≤ 0+0*f z+(y z-x z)
      linarith [show x z ≤ y z from hxy z]))
    simpa using ht
  exact ⟨{ toLinearMap := l, monotone' := hm },hl⟩

variable {Λ : C_c(Vec n,ℝ) →ₚ[ℝ] ℝ}

theorem Supported.le_one (h : Supported Λ f M ρ) {x : C_c(Vec n,ℝ)}
    (hx : ∀ z, x z ≤ 1) : Λ x ≤ 1 := by
  have hv := h 0 1 0 (-x) (cone_nonneg le_rfl (fun z => by simpa using hx z))
  rw [map_neg] at hv
  linarith

theorem exists_plateau {K : Set (Vec n)} (hK : IsCompact K) :
    ∃ x : C_c(Vec n,ℝ), (∀ z, x z ∈ Icc 0 1) ∧ ∀ z ∈ K, x z = 1 := by
  obtain ⟨x,hx,hxs,_,h⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  exact ⟨⟨x,hxs⟩,h,hx⟩

theorem Supported.mass_le_one (h : Supported Λ f M ρ) : rieszMeasure Λ univ ≤ 1 := by
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  obtain ⟨x,hx,hx'⟩ := exists_plateau hK
  refine (rieszMeasure_le_of_eq_one Λ (fun z => (hx z).1) hK hx').trans ?_
  exact ENNReal.ofReal_le_one.mpr (h.le_one fun z => (hx z).2)

theorem Supported.plateau (h : Supported Λ f M ρ) (B : ℝ) (hB : 0 < B) :
    ∃ x : C_c(Vec n,ℝ), (∀ z, x z ∈ Icc 0 1) ∧ B*(1-Λ x) ≤ M := by
  obtain ⟨x,hx,hx'⟩ := exists_plateau (isCompact_closedBall (0 : Vec n) (Real.exp B))
  have hv (z : Vec n) : 0 ≤ fs z/2-B+B*x z := by
    rcases le_or_gt (fs z/2) B with hy|hy
    · have hz : z ∈ box 0 (Real.exp B) := by
        intro i
        simpa using (fs_bound z i).trans (Real.exp_le_exp.mpr hy)
      rw [box_eq_closedBall (Real.exp_nonneg _)] at hz
      rw [hx' z hz]
      linarith [fs_nonneg z]
    linarith [mul_nonneg hB.le (hx z).1]
  have hc : Cone 1 (fun z => -B+0*f z+(B • x) z) := by
    have he := cone_poly (p:=(1:ZPoly n)) (f:=fun z => -B+0*f z+(B • x) z) (l:=1)
      one_ne_zero (by simp) (fun z => by
        simp only [map_one,norm_one,Nat.cast_one,one_mul,zero_mul,add_zero,
          CompactlySupportedContinuousMap.smul_apply,smul_eq_mul,Real.one_le_exp_iff]
        linarith [hv z])
    simpa only [Nat.cast_one] using he
  have he := h 1 (-B) 0 (B • x) hc
  rw [map_smul,smul_eq_mul] at he
  exact ⟨x,hx,by linarith⟩

theorem Supported.probability (h : Supported Λ f M ρ) (hM : 0 ≤ M) : IsProbabilityMeasure (rieszMeasure Λ) := by
  refine ⟨le_antisymm h.mass_le_one ?_⟩
  by_contra! hv
  let s := (rieszMeasure Λ univ).toReal
  have hs : s < 1 := by simpa using (ENNReal.toReal_lt_toReal (by exact ne_top_of_lt hv) ENNReal.one_ne_top).mpr hv
  let B := (M+1)/(1-s)
  have hp : 0 < B := by positivity
  obtain ⟨x,hx,hB⟩ := h.plateau B hp
  have ht : Λ x ≤ s := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_lt hv)).mp
    (le_rieszMeasure_tsupport_subset Λ hx (subset_univ _))
  have he : B*(1-s) = M+1 := div_mul_cancel₀ _ (sub_pos.mpr hs).ne'
  linarith [mul_le_mul_of_nonneg_left ht hp.le]

end MeasureConstruction
end
end ZilberPink.Precision.DiskMoments
