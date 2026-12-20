import ZilberPink.HodgePatchesConclusion
import ZilberPink.HodgePatchesAnalytic
import ZilberPink.AdherenceIsolation

/-!
# Separated parameters on an analytic germ carrying a prescribed marking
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

theorem marked_center (hs : Generates S) (hw : w ∈ O) (he : deleted s w = P) :
    w ∈ markedLocus V x S s w O := by
  refine ⟨hw,fun _ _ h => h,?_⟩
  rw [he]
  exact ⟨V,x,id,rfl,rfl,rfl,rfl,by simpa only [image_id] using hs,fun _ _ => ⟨fun _ => rfl,rfl⟩⟩

theorem slice_of_twists {A : Set (Vec q)}
    (h : ∀ z ∈ A, (¬ ∀ i, IsAlgebraic ℚ (z i)) → Nonempty (ComplexGerms.ApproachingTwists A z)) :
    SliceIsolation A := by
  intro z hz k s ha hi
  by_contra! hn
  obtain ⟨B⟩ := h z hz (not_forall.mpr hn)
  exact B.not_isolated ⟨k,s,ha,hi⟩

/-- Analyticity is required at the original parameter only.
Isolation and connection descent are tested in the open set O. -/
theorem analytic_transport (hx : IsAlgebraic ℚ x.val) (hs : S.Finite) (ho : IsOpen O)
    (hw : w ∈ markedLocus V x S s w O)
    (ha : ComplexGerms.ZerosAt (markedLocus V x S s w O) w)
    (hi : SliceIsolation (markedLocus V x S s w O))
    (hd : descentOn V x S s (markedLocus V x S s w O)) :
    (∃ᶠ y in 𝓝 w, y ∈ markedLocus V x S s w O ∧ ∀ i, IsAlgebraic ℚ (y i)) ∧
    ∃ᶠ y in 𝓝 w, y ∈ markedLocus V x S s w O ∧
      Separation.SeparatedOn (parameterClosure w) y ∧ ∃ σ : ArithmeticAut, σ ∘ w = y := by
  have h := (covered_locus hx hs ho hd).analytic hw (fun _ hy => hy.2.1) ha hi
  refine ⟨h.mono fun _ hy => ⟨hy.1,hy.2.1⟩,?_⟩
  intro hn
  obtain ⟨z,⟨_,_,hy⟩,hn⟩ := (h.and_eventually (eventually_eventually_nhds.mpr hn)).exists
  obtain ⟨y,⟨hy,hs⟩,hn⟩ := (hy.and_eventually hn).exists
  exact hn ⟨hy,hs,conjugate_separated hs⟩

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
