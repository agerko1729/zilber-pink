import ZilberPink.ProjectionMotionRank
import ZilberPink.GaugeFamilyCorrect

/-!
# The ordinary return kernel without the polarization equations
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

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

include H in
theorem HodgeChart.loop_kernel : ∀ᶠ t in 𝓝 0, AnalyticAt ℂ H.loops t ∧
    (fderiv ℂ H.loops t).toLinearMap.ker = (tangentMap (active C (basis W)) x.val t).ker := by
  filter_upwards [H.nearby,(active_analytic C W).eventually_analyticAt] with t ht ha
  obtain ⟨h,hS,_⟩ := ht
  have hc : (punctures (v ∘ source C) t).card = l := by
    rw [punctures,Finset.card_image_of_injective _ h.distinct,Finset.card_fin]
  exact moving_pullback hS ha h.frame h.denominator hc h.normal

include H in
theorem HodgeChart.loop_leaves (hx : IsAlgebraic ℚ x.val) : ArithmeticLeaves C H.loops := by
  obtain ⟨A,hA,he⟩ := regular_tangent H.regular
    (marked_regular (w:=basis W) (fun j => value_regular C (W j))) H.poles hx H.nearby.self_of_nhds.1.frame
  apply arithmetic_leaves H.regular H.loop_kernel.self_of_nhds.1 hA
  filter_upwards [H.loop_kernel] with t ht
  rw [he]
  exact ht.2

/-- Every tangent direction of the arithmetic locus of the unmarked
data lifts, allowing a change of frame, to a solution of the
polynomial linear equations for first-order isomonodromy. -/
def LiftsVelocities (C : Specialization.Chart p n) (W : Slots d l → Ring h) (w : ℂ)
    {k : ℕ} (D : Specialization.Chart (source C 0) k) : Prop :=
  ∀ b : Vec k, ∃ a : Vec n, fderiv ℂ (source C) 0 a = fderiv ℂ D.g 0 b ∧
    tangentMap (active C (basis W)) w 0 a = 0

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
