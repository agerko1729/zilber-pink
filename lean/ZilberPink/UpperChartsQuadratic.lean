import ZilberPink.UpperCharts
import ZilberPink.RationalLieSpace
import ZilberPink.LieInclusion
import ZilberPink.YRRational
import ZilberPink.MRSpan

/-!
# Imaginary quadratic slopes and the rational point group

For an upper half-plane parameter, the point Lie algebra preserves
the first Hodge line exactly when the slope satisfies a quadratic
equation over the rationals.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace UpperCharts

def QuadraticSlope (τ : ℂ) : Prop := ∃ a b : ℚ, τ^2 = (a : ℂ)*τ + b

variable {τ : ℂ} (hτ : 0 < τ.im)
include hτ

theorem parabolic_iff (T : Mat 2) :
    T ∈ parabolic label (splitting τ) ↔ T 0 0 * τ + T 0 1 = τ*(T 1 0 * τ + T 1 1) := by
  constructor
  · intro h
    have hv := h 1 ![τ,1] ((step_one τ (star τ) _).mpr (by simp))
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using (step_one _ _ _).mp hv
  intro h p v hv
  rcases lt_trichotomy p 1 with hp | rfl | hp
  · rw [step_full (polarized hτ).basis (by omega)]
    exact mem_univ _
  · apply (step_one _ _ _).mpr
    have he := (step_one _ _ _).mp hv
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,he]
    linear_combination v 1 * h
  rw [step_high _ hp] at hv ⊢
  rw [mem_singleton_iff.mp hv,Matrix.mulVec_zero]
  rfl

private theorem grade_entry : grade 1 label (splitting τ) 1 0 ≠ 0 := by
  intro hz
  have h₁ := grade_piece 1 (polarized hτ).basis ((first τ (star τ) ![τ,1]).mpr (by simp))
  have h₀ := grade_piece 1 (polarized hτ).basis ((second τ (star τ) ![star τ,1]).mpr (by simp))
  have he := congrFun h₁ 1
  have he' := congrFun h₀ 1
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hz] at he he'
  rw [he] at he'
  norm_num at he'

theorem quadratic_of_lie (h : lie (pointGroup 1 label (splitting τ)) ⊆ parabolic label (splitting τ)) :
    QuadraticSlope τ := by
  let K := (Matrix.entryLinearMap ℂ ℂ (1 : Fin 2) (0 : Fin 2)).ker
  have hG := rational_pointGroup 1 label (splitting τ) (polarized hτ).basis
  obtain ⟨n,b,_,hb,hi⟩ := hG.integral_lie_basis
  have hn : ∃ i, b i 1 0 ≠ 0 := by
    by_contra! hn
    have he : lieSpace hG ≤ K := by
      rw [← hb,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact hn i
    exact grade_entry hτ (he (grade_mem_lie 1 label (splitting τ) (polarized hτ).basis))
  obtain ⟨i,hn⟩ := hn
  have hm : b i ∈ lieSpace hG := hb ▸ Submodule.subset_span (mem_range_self i)
  have he := (parabolic_iff hτ (b i)).mp (h hm)
  choose u hu using hi i
  refine ⟨((u 0 0 : ℚ)-u 1 1)/u 1 0,(u 0 1 : ℚ)/u 1 0,?_⟩
  push_cast
  simp only [hu]
  field_simp
  linear_combination -he

omit hτ in
private def companion (a b : ℚ) (hb : b ≠ 0) : RationalChange 2 := by
  let C : Matrix (Fin 2) (Fin 2) ℚ := !![a,b;1,0]
  let V : Matrix (Fin 2) (Fin 2) ℚ := !![0,1;1/b,-a/b]
  have hv : C * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C,V,Matrix.mul_apply,Fin.sum_univ_two,hb]
    field_simp
    ring
  let f := Rat.castHom ℂ
  have h : C.map f * V.map f = 1 := by rw [← Matrix.map_mul,hv];simp
  exact ⟨C.map f,V.map f,h,mul_eq_one_comm.mp h,fun i j => ⟨C i j,rfl⟩,fun i j => ⟨V i j,rfl⟩⟩

theorem group_of_quadratic (h : QuadraticSlope τ) :
    pointGroup 1 label (splitting τ) ⊆ parabolic label (splitting τ) := by
  obtain ⟨a,b,he⟩ := h
  have hb : b ≠ 0 := by
    intro hz
    have hu : τ*(τ-a) = 0 := by rw [hz,Rat.cast_zero,add_zero] at he;linear_combination he
    rcases mul_eq_zero.mp hu with hn | hn
    · simp [hn] at hτ
    · simp [sub_eq_zero.mp hn] at hτ
  let E := companion a b hb
  have hE : E.l = !![(a:ℂ),(b:ℂ);1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E,companion]
  have hp : E.l ∈ parabolic label (splitting τ) := by
    rw [parabolic_iff hτ,hE]
    simpa [pow_two] using he.symm
  intro T hT
  have hh := (E.commute_pointGroup_of_parabolic (polarized hτ) hp hT).eq
  rw [hE] at hh
  have h₀ := congrArg (fun X : Mat 2 => X 1 0) hh
  have h₁ := congrArg (fun X : Mat 2 => X 1 1) hh
  simp [Matrix.mul_apply,Fin.sum_univ_two] at h₀ h₁
  apply (parabolic_iff hτ _).mpr
  linear_combination -τ*h₀ - h₁ - T 1 0 * he

theorem lie_iff_quadratic :
    lie (pointGroup 1 label (splitting τ)) ⊆ parabolic label (splitting τ) ↔ QuadraticSlope τ :=
  ⟨quadratic_of_lie hτ,fun h => lie_subset_submodule (U := parabolicSpace _ _) (group_of_quadratic hτ h)⟩

end UpperCharts

end
end ZilberPink.Coordinates
