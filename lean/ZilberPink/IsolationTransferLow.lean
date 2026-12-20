import ZilberPink.IsolationTransferLevel
import ZilberPink.LowFamilyMoves

/-!
# Nonalgebraic isolated scalars force deficient rank in every tuple containing them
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

theorem isolated_scalar_of_rank {u : Vec q} {j : Fin q} (hi : u j ∈ RigidData.allEntries)
    {k m : ℕ} (A : Specialization.Chart u k) (hk : k ≤ m) (hu : u ∉ lowTuples q m) :
    IsAlgebraic ℚ (u j) := by
  obtain ⟨P,r,V,x,hx,hi⟩ := IsolationTransfer.witness_of_entry hi
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V x hx u
  letI := hS
  exact isolated_entry_of_rank H j hi A (hk.trans (project_rank_ge H hx hu))

theorem isolated_scalar_on_ball {k : ℕ} (D : ProjectionPatches.ParameterBall k q) {b : Vec k} (hb : b ∈ D.U)
    (hn : D.g b ∉ lowTuples q k) {j : Fin q} (hi : D.g b j ∈ RigidData.allEntries) :
    IsAlgebraic ℚ (D.g b j) := by
  obtain ⟨m,⟨E⟩⟩ := Specialization.exists_chart (D.g b)
  exact isolated_scalar_of_rank hi E (D.compares hb E).1 hn


end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
