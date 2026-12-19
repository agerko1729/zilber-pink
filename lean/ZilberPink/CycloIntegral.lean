import ZilberPink.CycloScaled
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# One denominator controls all specialized monic factors
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} [NumberField E] (F : Polynomial (Polynomial E))

theorem exists_denominator :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ z : ℂ, IsIntegral ℤ z → ∀ i, IsIntegral ℤ ((atValue F z).coeff i * d) := by
  classical
  letI : Algebra.IsAlgebraic ℤ E := IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic ℚ E)
  let S := F.support.biUnion fun i => (F.coeff i).support.image (F.coeff i).coeff
  obtain ⟨d,hd,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ S
  have hh (i j : ℕ) : IsIntegral ℤ (((F.coeff i).coeff j:ℂ)*d) := by
    rcases eq_or_ne ((F.coeff i).coeff j) 0 with h₀|h₀
    · simp [h₀,isIntegral_zero]
    have hv : F.coeff i ≠ 0 := fun he => h₀ (by rw [he,coeff_zero])
    have hs : (F.coeff i).coeff j ∈ S := Finset.mem_biUnion.mpr
      ⟨i,mem_support_iff.mpr hv,Finset.mem_image.mpr ⟨j,mem_support_iff.mpr h₀,rfl⟩⟩
    have he : IsIntegral ℤ (algebraMap E ℂ (d • (F.coeff i).coeff j)) := (h _ hs).algebraMap
    rw [zsmul_eq_mul,map_mul,map_intCast,mul_comm] at he
    exact he
  refine ⟨d,hd,fun z hz i => ?_⟩
  rw [atValue,coeff_map]
  change IsIntegral ℤ ((F.coeff i).eval₂ (algebraMap E ℂ) z * d)
  rw [eval₂_eq_sum_range,Finset.sum_mul]
  exact IsIntegral.sum _ fun j _ => by rw [mul_right_comm]; exact (hh i j).mul (hz.pow _)

variable {f g : Polynomial ℂ} {d : ℤ}

theorem integral_factor (hm : f.Monic) (hn : f.natDegree ≠ 0)
    (hd : d ≠ 0) (h : ∀ i, IsIntegral ℤ (f.coeff i*d)) (hg : g.Monic) (he : g ∣ f) (i : ℕ) :
    IsIntegral ℤ (g.coeff i*(d:ℂ)^(g.natDegree-i)) := by
  have hd' : (d:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  let F := f.scaleRoots (d:ℂ)
  let G := g.scaleRoots (d:ℂ)
  have hF : F.Monic := (monic_scaleRoots_iff _).mpr hm
  have hG : G.Monic := (monic_scaleRoots_iff _).mpr hg
  have he' : G ∣ F := (scaleRoots_dvd_iff _ _ (IsUnit.mk0 _ hd')).mpr he
  have hn' : F.natDegree ≠ 0 := by rwa [show F = _ from rfl,natDegree_scaleRoots]
  have hc (j : ℕ) : IsIntegral ℤ (F.coeff j) := by
    rw [show F = f.scaleRoots (d:ℂ) from rfl,coeff_scaleRoots]
    rcases lt_trichotomy j f.natDegree with hj|rfl|hj
    · obtain ⟨k,hk⟩ : ∃ k, f.natDegree-j = k+1 := ⟨f.natDegree-j-1,by omega⟩
      rw [hk,pow_succ',← mul_assoc]
      exact (h j).mul ((isIntegral_algebraMap (x:=d)).pow k)
    · simp [hm.coeff_natDegree,isIntegral_one]
    · rw [coeff_eq_zero_of_natDegree_lt hj,zero_mul]; exact isIntegral_zero
  have hr (x : ℂ) (hx : G.IsRoot x) : IsIntegral ℤ x := by
    apply IsIntegral.of_aeval_monic_of_isIntegral_coeff hF hn' _ hc
    obtain ⟨u,hu⟩ := he'
    rw [hu,eval_mul,hx,zero_mul]
    exact isIntegral_zero
  rw [← coeff_scaleRoots]
  exact isIntegral_coeff_of_factors G (by rw [hG]; exact isIntegral_one) (IsAlgClosed.splits _) hr i

end
end ZilberPink.CycloSpecialization
