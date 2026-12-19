import ZilberPink.LegendreMatch
import ZilberPink.UpperCharts

/-!
# Composition and uniqueness of projective period matches
-/

namespace ZilberPink.Legendre.Matches

open Coordinates Function Set Filter
open scoped Topology
noncomputable section

variable {T U : Mat 2} {a b c : ℂ}

theorem compose (hU : Matches U b c) (hT : Matches T a b) : Matches (U*T) a c := by
  unfold Matches at *
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  linear_combination (T 1 0*a+T 1 1)*hU + (U 0 0-c*U 1 0)*hT

theorem scaled (h : Matches T a b) (c : ℂ) : Matches (c • T) a b := by
  unfold Matches at *
  simp only [Matrix.smul_apply,smul_eq_mul]
  linear_combination c*h

theorem unscaled (h : Matches (c • T) a b) (hc : c ≠ 0) : Matches T a b := by
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using h.scaled c⁻¹

theorem inverse (h : Matches T a b) : Matches T⁻¹ b a := by
  rw [Matrix.inv_def]
  apply scaled
  unfold Matches at *
  simp [Matrix.adjugate_fin_two]
  linear_combination -h

private theorem scalar_of_three (ha : Matches T a a) (hb : Matches T b b) (hc : Matches T c c)
    (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c) : T = T 0 0 • (1 : Mat 2) := by
  have key (x : ℂ) (hx : x ≠ a) (he : Matches T x x) :
      T 1 0 * (x+a) + T 1 1 - T 0 0 = 0 := by
    have hu : (x-a)*(T 1 0 * (x+a) + T 1 1 - T 0 0) = 0 := by
      unfold Matches at ha he
      linear_combination ha - he
    exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr hx)
  have h₁ := key b hba hb
  have h₂ := key c hca hc
  have hz : T 1 0 * (b-c) = 0 := by linear_combination h₁-h₂
  have h₃ := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hbc)
  have h₄ : T 1 1 = T 0 0 := by simpa only [h₃,zero_mul,zero_add,sub_eq_zero] using h₁
  have h₅ : T 0 1 = 0 := by
    unfold Matches at ha
    rw [h₃,h₄] at ha
    linear_combination ha
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₃,h₄,h₅]

theorem proportional {X : Type*} [TopologicalSpace X] {x : X} {f g : X → ℂ}
    (hf : ContinuousAt f x) (hn : ¬ ∀ᶠ y in 𝓝 x, f y = f x)
    (ht : T.det ≠ 0) (hT : ∀ᶠ y in 𝓝 x, Matches T (f y) (g y))
    (hU : ∀ᶠ y in 𝓝 x, Matches U (f y) (g y)) : ∃ c : ℂ, U = c • T := by
  let A := T⁻¹*U
  have he : ∀ᶠ y in 𝓝 x, Matches A (f y) (f y) := by
    filter_upwards [hT,hU] with y h k
    exact h.inverse.compose k
  have hfreq : ∃ᶠ y in 𝓝 x, f y ≠ f x := not_eventually.mp hn
  obtain ⟨b,hb,he'⟩ := (hfreq.and_eventually he).exists
  obtain ⟨c,hc,he'',hcb⟩ := (hfreq.and_eventually (he.and (hf.eventually_ne hb.symm))).exists
  have hh := scalar_of_three he.self_of_nhds he' he'' hb hc hcb.symm
  refine ⟨A 0 0,?_⟩
  calc
    U = T*A := by rw [show A = T⁻¹*U from rfl,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),one_mul]
    _ = A 0 0 • T := by nth_rw 1 [hh]; rw [mul_smul_comm,mul_one]

end
end ZilberPink.Legendre.Matches
