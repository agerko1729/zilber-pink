import ZilberPink.ProjectionMotionRank
import ZilberPink.LowFamilyTuples
import ZilberPink.MotionNormalizedUniversal

/-!
# Deficient tuples under the universal trace test have smaller arithmetic dimension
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

open ScottMotion

theorem dimension_of_low {j k i : ℕ} (h : ∀ P, OmissionTest P) {u : Vec q} (hu : u ∈ lowTuples q j)
    (σ : Fin i → Fin q) (A : Specialization.Chart (u ∘ σ) k) : k < j := by
  simp only [lowTuples,mem_iUnion] at hu
  obtain ⟨r,d,l,b,e,z,_,⟨P,x,V,p,n,C,N,S,hS,H,hz,rfl,hf,hr⟩,rfl⟩ := hu
  letI := hS
  have hx : IsAlgebraic ℚ x.val := hz.symm ▸ mem_algebraicClosure_iff.mp z.property
  let ρ := fun j : Fin l => Fintype.equivFin (Packet d l (count r b q)) (.inr (.inl j))
  let π := fun j : Fin q => entryIdx d l b q (.inr (.inr j))
  simp only [Function.comp_apply,base_unmark] at A
  have hk := H.rank_of_aligns ρ rfl π σ A hf hx (((h P).omits V x).aligns hx)
  exact lt_of_le_of_lt hk hr

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
