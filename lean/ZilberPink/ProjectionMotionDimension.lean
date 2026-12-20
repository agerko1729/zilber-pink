import ZilberPink.LowFamilyBall
import ZilberPink.IsolationTransferLift

/-!
# Bounding the dimension of a coordinate projection from a local analytic factorization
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

open LowerDimension

open ConstantRank GaugeFamily

theorem dimension_of_specialized_projection {j k : ℕ} {u : Vec h}
    (π : Fin q → Fin h) (σ : Fin l → Fin q) (τ : Fin j → Fin q)
    (A : Specialization.Chart (u ∘ π ∘ σ) k) {B : Vec j → Vec q}
    (hb : AnalyticAt ℂ B (u ∘ π ∘ τ))
    (he : ∀ᶠ y in 𝓝 u, Specialization.Specializes u y → B (y ∘ π ∘ τ) = y ∘ π) :
    k ≤ j := by
  obtain ⟨J,hJ,h₀,hv⟩ := LowerDimension.lift_projection u (π ∘ σ)
  let L := J ∘ A.g
  have hL : AnalyticAt ℂ L 0 := hJ.comp_of_eq A.analytic A.center
  have hz : L 0 = u := (congrArg J A.center).trans h₀
  let F := select (π ∘ τ) ∘ L
  let G := retract A ∘ select σ ∘ B
  have hf : AnalyticAt ℂ F 0 := ((select _).analyticAt _).comp hL
  have hg : AnalyticAt ℂ G (u ∘ π ∘ τ) := (ProjectionPatches.analytic_retract A _).comp (((select σ).analyticAt _).comp hb)
  have hc : F 0 = u ∘ π ∘ τ := congrArg (select (π ∘ τ)) hz
  have ht := A.analytic.continuousAt.tendsto
  rw [A.center] at ht
  have hl := hL.continuousAt.tendsto
  rw [hz] at hl
  exact (inverse_in_dimension hf hg hc (by
    filter_upwards [ht.eventually hv,hl.eventually he,A.lands,A.coords] with t hv he hs hcoord
    obtain ⟨hs,hu⟩ := hv hs
    change retract A (B (L t ∘ π ∘ τ) ∘ σ) = t
    rw [he hs,Function.comp_assoc,show L t ∘ π ∘ σ = A.g t from hu,retract,hcoord,add_sub_cancel_left])).1

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
