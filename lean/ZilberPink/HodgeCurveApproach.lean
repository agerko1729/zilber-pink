import ZilberPink.HodgeCurveSpheres
import ZilberPink.AdherenceIsolation

/-!
# Approximation by regular families gives arbitrarily small marked spheres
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

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

open ProjectionPatches
variable {s : Fin l → Fin q} {w : Vec q} {O : Set (Vec q)}

theorem spheres_of_twists {A : Set (Vec q)} (B : ComplexGerms.ApproachingTwists A w) :
    MeetsSpheres A w := by
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp B.near
  refine ⟨R,hR,fun r hr => ?_⟩
  obtain ⟨z,hz,he⟩ := B.on_sphere hr.1 ((Metric.closedBall_subset_closedBall hr.2.le).trans hb)
  exact ⟨z,hz.1,he⟩

theorem separated_of_twists (hx : IsAlgebraic ℚ x.val) (hs : S.Finite) (ho : IsOpen O)
    (D : Specialization.Chart w 1) (B : ComplexGerms.ApproachingTwists (markedLocus V x S s w O) w) :
    ∃ᶠ y in 𝓝 w, y ∈ markedLocus V x S s w O ∧
      Separation.SeparatedOn (parameterClosure w) y ∧ ∃ σ : ArithmeticAut, σ ∘ w = y :=
  separated_of_spheres hx hs ho D (spheres_of_twists B)

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
