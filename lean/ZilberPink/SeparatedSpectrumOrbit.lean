import ZilberPink.MotionNormalizedIntegral
import ZilberPink.IntegralCentersSeparate

/-!
# Transport of all ordinary trace integrality by a single coefficient conjugation
-/

namespace ZilberPink.ScottMotion.SeparatedSpectrum

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open Energy.Characters LogDegree ArithmeticKernel FrameTuple FreeCoordinates GaugeFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {P Q : Finset ℂ} {x : punctured P}
    {V : Variation (model P) r} {A : ℂ → Mat r}
    {d : Fin r → ℤ} {W : Slots d l → Ring h} {s : Fin l → Fin h} {u : Vec h}

theorem integral_of_image (σ : ArithmeticAut) (ha : IntegralSpectra (P.image σ) (conjugate σ A)) :
    IntegralSpectra P A := by
  intro τ
  let ρ := σ.symm.trans τ
  have he : ρ ∘ σ = τ := funext fun t => congrArg τ (σ.symm_apply_apply t)
  have hm : (P.image σ).image ρ = P.image τ := by rw [Finset.image_image,he]
  have hv : conjugate ρ (conjugate σ A) = conjugate τ A := by
    funext t
    obtain ⟨z,rfl⟩ := τ.surjective t
    rw [conjugate_apply,show τ z = ρ (σ z) from (congrFun he z).symm,conjugate_apply,conjugate_apply]
    ext i j
    exact congrFun he _
  have hi := ha ρ
  rwa [hm,hv] at hi

theorem integral_iff_image (σ : ArithmeticAut) :
    IntegralSpectra (P.image σ) (conjugate σ A) ↔ IntegralSpectra P A := by
  refine ⟨integral_of_image σ,fun h => integral_of_image σ.symm ?_⟩
  have hv : conjugate σ.symm (conjugate σ A) = A := by
    funext t
    rw [show t = σ.symm (σ t) from (σ.symm_apply_apply t).symm,conjugate_apply,conjugate_apply,σ.symm_apply_apply]
    ext i j
    exact σ.symm_apply_apply _
  rw [hv,Finset.image_image,show σ.symm ∘ σ = id from funext σ.symm_apply_apply,Finset.image_id]
  exact h

open TubeModel

theorem image_rank (σ : ArithmeticAut) (k : ℕ) (h : RankBound (P.image σ) k) : RankBound P k := by
  intro a ha hi
  apply h (σ ∘ a) (fun i => Finset.mem_image_of_mem σ (ha i))
  exact hi.map' (f:=σ.toAlgHom.restrictScalars ℚ) σ.injective

end
end ZilberPink.ScottMotion.SeparatedSpectrum
