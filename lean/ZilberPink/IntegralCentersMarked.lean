import ZilberPink.IntegralCentersSeparate
import ZilberPink.HodgePatchesPropagation

/-!
# A countable arithmetic pole test sufficient for passage to separated parameters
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

variable {R : Set (Path x x)} {s : Fin l → Fin q} {u : Vec q} {O : Set (Vec q)}

theorem marked_isolated (V : Variation (AffineLine.model P) r) (hx : IsAlgebraic ℚ x.val)
    (hr : R.Finite) (hg : Generates R) (ho : IsOpen O) (hu : u ∈ O) (hs : deleted s u = P) :
    ∃ᶠ w in 𝓝 u, w ∈ markedLocus V x R s u O ∧ deleted s w ∈ isolatedConfigurations := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V x hx u
  letI := hS
  exact isolated_on_marked H hx hr hg ho hu hs

/-- The assumptions do not involve local analyticity of the entire
marked locus. Both arithmetic assertions remain open. -/
theorem marked_separated (hi : AlgebraicIsolatedPoles) (h₃ : ThreePointConnections)
    (V : Variation (AffineLine.model P) r) (hx : IsAlgebraic ℚ x.val)
    (hr : R.Finite) (hg : Generates R) (ho : IsOpen O) (hu : u ∈ O) (hs : deleted s u = P) :
    ∃ᶠ w in 𝓝 u, w ∈ markedLocus V x R s u O ∧ Separation.SeparatedOn (parameterClosure u) w ∧
      ∃ σ : ArithmeticAut, σ ∘ u = w := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V x hx u
  letI := hS
  exact separated_on_marked H hi h₃ hx hr hg ho hu hs


end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
