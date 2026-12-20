import ZilberPink.MovingPuncturesAction
import ZilberPink.ArithmeticOrbitNear

/-!
# Arithmeticity from integrality in adjustable frames on nearby conjugates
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

theorem specializes_act (σ : ArithmeticAut) (t : Vec h) : Specialization.Specializes t (σ ∘ t) := by
  intro p hp
  change GaugeDescent.value (σ ∘ t) p = 0
  rw [GaugeDescent.value_act,show GaugeDescent.value t p = 0 from hp,map_zero]

/-- Initial frames may be independently adjusted at each nearby
conjugate. No conjugation of the original Hodge filtration is required. -/
theorem IsolatedData.algebraic_of_conjugates {b : Vec (h+r*r)} {z : ℂ} (hi : IsolatedData W v z b)
    (hc : ∀ U ∈ 𝓝 b, ∀ᶠ t in 𝓝 b, (∃ σ : ArithmeticAut, σ ∘ b = t) →
      ∃ y ∈ U, base h r y = base h r t ∧ IntegralAt W v z y) :
    ∀ i, IsAlgebraic ℚ (base h r b i) := by
  intro i
  apply LowerDimension.algebraic_of_local_fixed (x:=b) (i:=Fin.castAdd (r*r) i)
  filter_upwards [hc _ hi.2] with t ht hs
  obtain ⟨y,hy,he,hu⟩ := ht hs
  have hn : Specialization.Specializes (base h r b) (base h r y) := by
    rw [he]
    obtain ⟨σ,rfl⟩ := hs
    exact specializes_act σ _
  exact congrFun (he.symm.trans (hy hn hu)) i


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
