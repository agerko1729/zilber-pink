import ZilberPink.SpinPointRotationRational
import ZilberPink.SpinPointRotationEigen

/-! Arbitrarily small rational isometries with a specified simple eigenline. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Rotation

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3}
local notation "ι" => algebraMap ℚ ℂ

private theorem small_scaled_grade (hB : Polarized 0 a Q B) (hs : Shape a)
    (hr : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup 0 a B hB.basis)) = 0)
    {L : Set (Mat 3)} (hL : L ∈ 𝓝 (1 : Mat 3)) :
    ∃ (t : ℂ) (Y : Square 3 ℚ), t ≠ 0 ∧ Y.map ι = t • grade 0 a B ∧
      (1+Y.map ι).det ≠ 0 ∧ (1-Y.map ι).det ≠ 0 ∧ 1-t*2 ≠ 0 ∧ cayley (Y.map ι) ∈ L := by
  obtain ⟨A,r,hr',hA⟩ := rational_grade_multiple hB hs hr
  let X := fun s : ℝ => ((s : ℂ) * r) • grade 0 a B
  have hX : Continuous X := by unfold X;fun_prop
  have hx : X 0 = 0 := by simp [X]
  have h₁ : ∀ᶠ s in 𝓝 0, (1+X s).det ≠ 0 :=
    (continuous_const.add hX).matrix_det.continuousAt.eventually_ne (by simp [hx])
  have h₂ : ∀ᶠ s in 𝓝 0, (1-X s).det ≠ 0 :=
    (continuous_const.sub hX).matrix_det.continuousAt.eventually_ne (by simp [hx])
  have h₃ : ∀ᶠ s : ℝ in 𝓝 0, 1-(s:ℂ)*r*2 ≠ 0 :=
    (by fun_prop : ContinuousAt (fun s : ℝ => 1-(s:ℂ)*r*2) 0).eventually_ne (by simp)
  have h₄ : ∀ᶠ s in 𝓝 0, cayley (X s) ∈ L := by
    have h := ((continuousAt_cayley h₂.self_of_nhds).comp hX.continuousAt).tendsto
    simp only [Function.comp_apply,hx,cayley_zero] at h
    exact h.eventually hL
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (h₁.and (h₂.and (h₃.and h₄)))
  obtain ⟨q,h₀,hq⟩ := exists_rat_btwn hε
  have hh := he (show (q : ℝ) ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos h₀];exact hq)
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  have hm : (q • A).map ι = ((q : ℂ)*r) • grade 0 a B := by
    rw [mul_smul,←hA];ext;exact map_mul ι _ _
  refine ⟨_,q • A,mul_ne_zero hn hr',hm,?_⟩
  rw [hm]
  simpa only [X,Complex.ofReal_ratCast] using hh

theorem exists_point_rotation (hB : Polarized 0 a Q B) (hs : Shape a)
    (hr : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup 0 a B hB.basis)) = 0)
    {v : Vec 3} (hn : v ≠ 0) (hp : v ∈ piece a B 1) {L : Set (Mat 3)} (hL : L ∈ 𝓝 (1 : Mat 3)) :
    ∃ R : RationalChange 3, Isom Q R ∧ R.l ∈ L ∧ ∃ c : ℂ, R.l.mulVec v = c • v ∧
      ∀ u, R.l.mulVec u = c • u → ∃ t : ℂ, u = t • v := by
  obtain ⟨t,Y,ht,he,hy,hz,hc,hl⟩ := small_scaled_grade hB hs hr hL
  have hk : Y.transpose * Q = -(Q * Y) := by
    apply Matrix.map_injective (ι).injective
    change (ι).mapMatrix (Y.transpose * Q) = (ι).mapMatrix (-(Q * Y))
    rw [map_mul,map_neg,map_mul]
    change (Y.map ι).transpose * Q.map ι = -(Q.map ι * Y.map ι)
    rw [he,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,grade_skew hB,smul_neg]
  obtain ⟨R,hR,he'⟩ := rational_cayley hk hy hz
  obtain ⟨J⟩ := exists_indices hB hs
  refine ⟨R,hR,he'.symm ▸ hl,(1+t*2)/(1-t*2),?_,?_⟩
  · rw [he',cayley_eigen_iff hz hc,he,smul_mulVec,grade_piece 0 hB.basis hp,mul_smul]
    norm_num
  intro u hu
  rw [he',cayley_eigen_iff hz hc,he,smul_mulVec,mul_smul] at hu
  exact J.grade_high hB.basis hn hp (smul_right_injective _ ht hu)

end
end ZilberPink.Fuchsian.SpinSquare
