import ZilberPink.SpinRotateCayley

/-! Every ordinary open patch of rational isometries spans a space stable under infinitesimal isometries. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

local notation "ι" => algebraMap ℚ ℂ
variable {Q : Square 3 ℚ} {U : Set (Mat 3)}

def patch (Q : Square 3 ℚ) (U : Set (Mat 3)) :=
  {R : RationalChange 3 | Isom Q R ∧ R.l ∈ U}

def space (Q : Square 3 ℚ) (U : Set (Mat 3)) :=
  Submodule.span ℂ ((fun R : RationalChange 3 => R.l) '' patch Q U)

theorem in_space {R : RationalChange 3} (h : R ∈ patch Q U) : R.l ∈ space Q U :=
  Submodule.subset_span ⟨R,h,rfl⟩

private theorem cayley_sub (X : Mat 3) (hd : (1-X).det ≠ 0) :
    cayley X - 1 = (2 : ℂ) • (X * (1-X)⁻¹) := by
  have he := (1-X).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd)
  calc
    _ = (1+X) * (1-X)⁻¹ - (1-X) * (1-X)⁻¹ := by rw [he]; rfl
    _ = _ := by rw [add_mul,sub_mul,two_smul]; abel

theorem skew_mul (ho : IsOpen U) {A : Square 3 ℚ} (hA : A.transpose * Q = -(Q * A))
    {T : Mat 3} (ht : T ∈ space Q U) : A.map ι * T ∈ space Q U := by
  let S := space Q U
  let X := A.map ι
  suffices h : S ≤ S.comap (LinearMap.mulLeft ℂ X) from h ht
  apply Submodule.span_le.mpr
  rintro _ ⟨R,hR,rfl⟩
  change X * R.l ∈ S
  let u := fun n : ℕ => (1:ℚ) / (n+1)
  let Y := fun n => (u n : ℂ) • X
  have hc : Tendsto (fun n => (u n : ℂ)) atTop (𝓝 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hy : Tendsto Y atTop (𝓝 0) := by simpa [Y] using hc.smul_const X
  have h₁ : Continuous (fun Y : Mat 3 => (1+Y).det) := (continuous_const.add continuous_id).matrix_det
  have h₂ : Continuous (fun Y : Mat 3 => (1-Y).det) := (continuous_const.sub continuous_id).matrix_det
  have hu : ∀ᶠ n in atTop, cayley (Y n) * R.l ∈ U := by
    have h := ((continuousAt_cayley (X:=0) (by simp)).tendsto.comp hy).mul_const R.l
    rw [cayley_zero,one_mul] at h
    exact h.eventually (ho.mem_nhds hR.2)
  have hi : ContinuousAt Inv.inv (1 : Mat 3) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp)
  have ht' : Tendsto (fun n => 1 - Y n) atTop (𝓝 1) := by simpa using hy.const_sub 1
  have hd := ((hi.tendsto.comp ht').const_mul X).mul_const R.l
  rw [inv_one,mul_one] at hd
  apply S.closed_of_finiteDimensional.mem_of_tendsto hd
  filter_upwards [hu,hy.eventually (h₁.continuousAt.eventually_ne (y:=0) (by simp)),
    hy.eventually (h₂.continuousAt.eventually_ne (y:=0) (by simp))] with n hn hp hm
  have he : (u n • A).map ι = Y n := by ext; simp [Y,X]
  have ha : (u n • A).transpose * Q = -(Q * (u n • A)) := by
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hA,smul_neg]
  obtain ⟨F,hF,hf⟩ := rational_cayley ha (he.symm ▸ hp) (he.symm ▸ hm)
  rw [he] at hf
  have hs : (F*R).l ∈ S := in_space ⟨hF.mul hR.1,show F.l * R.l ∈ U by rwa [hf]⟩
  have hv : (cayley (Y n) - 1) * R.l ∈ S := by
    rw [sub_mul,one_mul,← hf]
    exact S.sub_mem hs (in_space hR)
  have hn' : (2 : ℂ) * u n ≠ 0 :=
    mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr (ne_of_gt (by unfold u; positivity)))
  rw [cayley_sub _ hm, Matrix.smul_mul,show Y n = (u n : ℂ) • X from rfl,
    Matrix.smul_mul,Matrix.smul_mul,smul_smul] at hv
  exact (S.smul_mem_iff hn').mp hv

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
