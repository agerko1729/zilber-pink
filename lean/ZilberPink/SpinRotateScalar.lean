import ZilberPink.SpinRotateAxis
import ZilberPink.SpinRotateCoordinate

/-! A projective transformation fixing an immersed arc of a nonsingular conic is scalar. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3} {x : ℂ} {v : ℂ → Vec 3}

theorem scalar_of_ray (hB : Polarized 0 a Q B) (hs : Shape a) (hv : AnalyticAt ℂ v x)
    (hn : v x ≠ 0) (hp : v x ∈ piece a B 1) (hm : ∀ c : ℂ, deriv v x ≠ c • v x)
    (he : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0)
    {T : Mat 3} (h : ∀ᶠ t in 𝓝 x, ∃ c : ℂ, T.mulVec (v t) = c • v t) :
    ∃ c : ℂ, T = c • (1 : Mat 3) := by
  obtain ⟨A,u,hA,hu,hd,hf⟩ := Rotation.to_axis hB hs hv hn hp hm he
  let M := A*T*A⁻¹
  have hunit := isUnit_iff_ne_zero.mpr hA
  have heq : M*A = A*T := by simp [M,mul_assoc,A.nonsing_inv_mul hunit]
  have hg : ∀ᶠ t in 𝓝 x, ∃ c : ℂ, M.mulVec (axis (u t)) = c • axis (u t) := by
    filter_upwards [hf,h] with t ht ht'
    obtain ⟨b,hb,hb'⟩ := ht
    obtain ⟨c,hc⟩ := ht'
    refine ⟨c,?_⟩
    have h' : axis (u t) = b⁻¹ • A.mulVec (v t) := by rw [hb',smul_smul,inv_mul_cancel₀ hb,one_smul]
    rw [h',mulVec_smul,mulVec_mulVec,heq,←mulVec_mulVec,hc,mulVec_smul,smul_comm]
  have hm' := scalar_of_axis hu hd hg
  refine ⟨M 2 2,?_⟩
  have he' : (M 2 2 • (1 : Mat 3)) * A = A*T := by rw [←hm',heq]
  have hh := congrArg (fun Y : Mat 3 => A⁻¹ * Y) he'
  simpa only [Matrix.smul_mul,one_mul,Matrix.mul_smul,←mul_assoc,A.nonsing_inv_mul hunit] using hh.symm

end
end ZilberPink.Fuchsian.SpinSquare
