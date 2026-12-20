import ZilberPink.ZOTangent
import ZilberPink.ProjectionMotionDimension

/-!
# Arithmetic tangent spaces commute with coordinate projection
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open ConstantRank Specialization

theorem projected_relationTangent (z : Vec h) (π : Fin q → Fin h) :
    (relationTangent z).map (select π).toLinearMap = relationTangent (z ∘ π) := by
  obtain ⟨k,⟨D⟩⟩ := exists_chart z
  obtain ⟨j,⟨A⟩⟩ := exists_chart (z ∘ π)
  rw [← D.tangent_range,← A.tangent_range]
  let F := select π ∘ D.g
  have hF : AnalyticAt ℂ F 0 := ((select π).analyticAt _).comp D.analytic
  have h₀ : F 0 = z ∘ π := congrArg (select π) D.center
  have hdf : fderiv ℂ F 0 = (select π).comp (fderiv ℂ D.g 0) := by
    unfold F
    rw [fderiv_comp _ (select π).differentiableAt D.analytic.differentiableAt,(select π).fderiv]
  have hs : ∀ᶠ t in 𝓝 0, Specialization.Specializes (z ∘ π) (F t) := D.lands.mono fun _ h => specializes_proj π h
  apply le_antisymm
  · let J := retract A ∘ F
    have hJ : AnalyticAt ℂ J 0 := (ProjectionPatches.analytic_retract A _).comp hF
    have he : J 0 = 0 := by rw [show J 0 = retract A (F 0) from rfl,h₀];exact sub_self _
    have ht := hF.continuousAt.tendsto
    rw [h₀] at ht
    have hh : A.g ∘ J =ᶠ[𝓝 0] F := ((ht.eventually A.recover).and hs).mono fun _ h => h.1 h.2
    have hv := hh.fderiv_eq (𝕜:=ℂ)
    rw [fderiv_comp _ (he.symm ▸ A.analytic.differentiableAt) hJ.differentiableAt,he,hdf] at hv
    rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨fderiv ℂ J 0 b,DFunLike.congr_fun hv b⟩
  obtain ⟨L,hL,hl,hv⟩ := LowerDimension.lift_projection z π
  let G := L ∘ A.g
  have hG : AnalyticAt ℂ G 0 := hL.comp_of_eq A.analytic A.center
  have he : G 0 = z := (congrArg L A.center).trans hl
  let J := retract D ∘ G
  have hJ : AnalyticAt ℂ J 0 := (ProjectionPatches.analytic_retract D _).comp hG
  have hj : J 0 = 0 := by rw [show J 0 = retract D (G 0) from rfl,he];exact sub_self _
  have ht := hG.continuousAt.tendsto
  rw [he] at ht
  have ha := A.analytic.continuousAt.tendsto
  rw [A.center] at ha
  have hh : F ∘ J =ᶠ[𝓝 0] A.g := by
    filter_upwards [ht.eventually D.recover,ha.eventually hv,A.lands] with t ht hv hs
    obtain ⟨hs,he⟩ := hv hs
    exact (congrArg (select π) (ht hs)).trans he
  have hi := hh.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp _ (hj.symm ▸ hF.differentiableAt) hJ.differentiableAt,hj,hdf] at hi
  rintro _ ⟨b,rfl⟩
  exact ⟨_,⟨fderiv ℂ J 0 b,rfl⟩,DFunLike.congr_fun hi b⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
