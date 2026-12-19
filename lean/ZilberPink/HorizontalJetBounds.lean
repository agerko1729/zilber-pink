import ZilberPink.RestrictedJetFlags
import ZilberPink.HorizontalJetParameters

/-!
# The source-dimension correction to the restricted jet bound
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module Tensor
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {C : Mat r} {G H : Set (Mat r)}
    {φ U : Vec k → Mat r} {p : Vec k → Vec d} {S : Vec d → Mat r}

theorem restricted_of_horizontal (hG : RationalGroup G) (D : LineDetector H) (hH : RationalGroup H)
    (hφ : AnalyticAt ℂ φ 0) (hφ₀ : (φ 0).det ≠ 0)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0) (hS : AnalyticAt ℂ S 0)
    (hu : ∀ᶠ t in 𝓝 0, U t = (φ t)⁻¹ * S (p t)) (hu₀ : (U 0).det ≠ 0)
    (hC : C.det ≠ 0) (he : ∀ q, step a (U 0) q = step a C q) (hv : Balanced w a C D.v)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ φ t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range)
    {j : ℕ} (v : Fin j → Vec k) (hi : LinearIndependent ℂ (fun s => fderiv ℂ p 0 (v s)))
    (hk : ∀ s, fderiv ℂ φ 0 (v s) = 0)
    (hf : ∀ᶠ t in 𝓝 0, ∀ s, Tensor.weight w a s < 0 → (rho D.m D.k (U t)⁻¹).mulVec D.v s = 0) :
    ∃ m : ℕ, RestrictedParameters G φ m ∧
      (m:ℤ) + j + Filtered.rank (parabolicSpace a (U 0)) (lieSpace hG) ≤
        d + finrank ℂ (lieSpace hG) + Filtered.rank (parabolicSpace a (U 0)) (lieSpace hH) := by
  obtain ⟨l,R,q,A,hd,hR,hR₀,hq,hq₀,hA,hA₀,h⟩ := exists_compressed_parameters hφ hr hp hp₀ v hi hk
  have ht : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [hR₀] using hR.continuousAt.tendsto
  have hu' : ∀ᶠ t in 𝓝 0, U (R t) = (φ t)⁻¹ * S (A (q t)) := by
    filter_upwards [ht.eventually hu,h] with t he h
    rw [he,h.1,h.2]
  have h₀ : (U ∘ R) 0 = U 0 := congrArg U hR₀
  obtain ⟨m,hp,hr⟩ := restricted_of_flag (U := U ∘ R) hG D hH hφ hφ₀ hq hq₀ (hS.comp_of_eq hA hA₀)
    hu' (h₀.symm ▸ hu₀) hC (h₀.symm ▸ he) hv (ht.eventually hf)
  rw [h₀] at hr
  exact ⟨m,hp,by omega⟩

end
end ZilberPink.Coordinates.Jets
