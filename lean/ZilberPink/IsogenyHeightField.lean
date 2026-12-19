import ZilberPink.IsogenyHeightQuadratic
import ZilberPink.IsogenyHeightFieldCost
import ZilberPink.IsogenyHeightCube
import ZilberPink.PointSectorComparison

/-!
# A number field formulation of the elliptic height test

A uniform polynomial bound for the match index in the
degree and absolute heights is equivalent to testing
arithmetic point drops on the cube.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Precision Separation

theorem matchIndex_CM :
    ∃ N : ℕ, ∀ {b : ℕ}, 2 ≤ b → ∀ {x y : ℂ}, x ∈ exceptional → y ∉ twice →
      Cost x b → Cost y b → matchIndex x y ≤ b^N := by
  obtain ⟨C,_,hc⟩ := discriminant_arithmeticCost
  obtain ⟨k,hk⟩ := absorb_constant C 4
  obtain ⟨t,ht⟩ := matchIndex_discriminants
  refine ⟨(k+1)*t,fun {b} hb {x y} hx hy hX hY => ?_⟩
  by_cases hm : PeriodMatch x y
  swap
  · have hh := mt (matchIndex_pos_iff (by simp [twice,hx.1,hx.2.1]) hy).mp hm
    omega
  have hy' := exceptional_of_match hx hy hm
  have he (w : ℂ) (hw : w ∈ exceptional) (h : Cost w b) : discIndex w ≤ b^(k+1) :=
    (hk hb (hc (i:=0) h (mem_discIndex hw))).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_mul]
  exact ht (hb.trans (Nat.le_self_pow (by omega) _)) (he x hx hX) (he y hy' hY)
    (mem_discIndex hx) (mem_discIndex hy')

theorem determinantBound_iff_all :
    DeterminantBound ↔ ∃ N : ℕ, ∀ {b : ℕ}, 2 ≤ b → ∀ {x y : ℂ},
      x ∉ twice → y ∉ twice → Cost x b → Cost y b → matchIndex x y ≤ b^N := by
  rw [determinantBound_iff_matchIndex]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨t,ht⟩ := matchIndex_CM
    refine ⟨max k t,fun {b} hb {x y} hx hy hX hY => ?_⟩
    by_cases he : x ∈ exceptional
    · exact (ht hb he hy hX hY).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
    exact (hk hb hx hy hX hY he).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  rintro ⟨N,h⟩
  exact ⟨N,fun {b} hb {x y} hx hy hX hY _ => h hb hx hy hX hY⟩

/-- An isogeny estimate formulated using the period correspondence.
The cost is $[K:ℚ](2+h(x)+h(y))$ using absolute logarithmic heights. -/
def FieldEstimate : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (x y : K),
    σ x ∉ twice → σ y ∉ twice → (matchIndex (σ x) (σ y) : ℝ) ≤ C*(parameterCost x + parameterCost y)^N

theorem determinantBound_iff_fieldEstimate : DeterminantBound ↔ FieldEstimate := by
  rw [determinantBound_iff_all]
  constructor
  · rintro ⟨t,ht⟩
    let A := 2+(Module.finrank ℚ Gaussian.field:ℝ)
    have ha : 1 ≤ A := by unfold A; linarith only [Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ Gaussian.field)]
    refine ⟨(A+1)^t,t,by positivity,?_⟩
    intro K hK nK σ x y hx hy
    letI := hK
    letI := nK
    let B := parameterCost x + parameterCost y
    have hp := one_le_parameterCost x
    have hq := one_le_parameterCost y
    have he : 2 ≤ B := by unfold B; linarith only [hp,hq]
    let b := ⌈A*B⌉₊
    have hb : A*B ≤ (b:ℝ) := Nat.le_ceil _
    have hd : 2 ≤ b := by exact_mod_cast he.trans ((le_mul_of_one_le_left (by positivity) ha).trans hb)
    have hh : (b:ℝ) ≤ (A+1)*B := by
      have hh' := (Nat.ceil_lt_add_one (by positivity : 0 ≤ A*B)).le
      linarith only [he,hh']
    have hX : Cost (σ x) b := cost_of_field σ x ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity)).trans hb)
    have hY : Cost (σ y) b := cost_of_field σ y ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity)).trans hb)
    rw [← mul_pow]
    exact (show (matchIndex (σ x) (σ y):ℝ) ≤ (b:ℝ)^t by exact_mod_cast ht hd hx hy hX hY).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hh _)
  rintro ⟨C,N,hC,h⟩
  obtain ⟨t,ht⟩ := absorb_constant C (6*N)
  refine ⟨t,fun {b} hb {x y} hx hy hX hY => ht hb ?_⟩
  obtain ⟨K,hK,u,v,rfl,rfl,he⟩ := Cost.compositum hb hX hY
  letI := hK
  rw [pow_mul]
  exact (h K (algebraMap K ℂ) u v hx hy).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [one_le_parameterCost u,one_le_parameterCost v]) he _) hC.le)

theorem fieldEstimate_iff_comparison (z : cube.X) :
    FieldEstimate ↔ cubic.V.ArithmeticPointComparison z {x | cubic.V.pointOrbitRank x + 2 ≤ cubic.V.data.a (whole cube.X)} := by
  rw [← determinantBound_iff_fieldEstimate,determinantBound_iff_cube_drop,
    cubic.V.arithmeticPointComparison_iff_heights cube.smooth
      (ModelObj.origin.power_stable Factors.line ModelObj.origin_stable Factors.stable_line 3)]

end
end ZilberPink.Legendre.IsogenyHeight
